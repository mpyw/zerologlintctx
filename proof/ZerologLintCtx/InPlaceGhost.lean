import ZerologLintCtx.InPlace
import ZerologLintCtx.Silent

/-!
# A run that knows the events, and what `inPlace_sound` asks

`InPlace.lean` is the analyzer's walk. This file has what the proof of it in
`InPlaceSound.lean` stands on.

A value of `Prog` is a snapshot of what the chain gave (`Entry.results`). It
is right for an event only while nothing changes the event in place. So a run
here is `Prog.step` with a ghost beside it (`Ghost`, `GReach`): the event that
each value is (its origin, the call that made it), the state of each event,
and whether a `Ctx` call given a fresh context has run on it. A terminator
logs the state of the event its receiver is, not the snapshot
(`Ghost.logged`). The `St` half is a run of `Prog.step`, so `silent_sound`
holds for it.

The file also has the programs the theorem is for (`Prog.wfPlace`), and facts
about closures, the catalog and the order of the blocks.
-/

namespace ZerologLintCtx

open Verdict

/-! ## Closures -/

/-- `y` can be got to from `x` by the steps of `next`. -/
inductive Steps (next : Nat → List Nat) : Nat → Nat → Prop where
  | refl (x : Nat) : Steps next x x
  | tail {x y z : Nat} : Steps next x y → z ∈ next y → Steps next x z

theorem Steps.trans {next : Nat → List Nat} {x y z : Nat} (h1 : Steps next x y) (h2 : Steps next y z) :
    Steps next x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hz ih => exact Steps.tail ih hz

theorem Steps.single {next : Nat → List Nat} {x y : Nat} (h : y ∈ next x) : Steps next x y :=
  Steps.tail (Steps.refl x) h

theorem foldl_addNew_mem {xs : List Nat} :
    ∀ {l : List Nat} {x : Nat},
      x ∈ xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) l ↔ x ∈ l ∨ x ∈ xs := by
  induction xs with
  | nil => intro l x; simp
  | cons y ys ih =>
    intro l x
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hy : y ∈ l
    · simp only [hy, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hy
        · exact Or.inr h
    · simp only [hy, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_addNew {l xs : List Nat} {x : Nat} : x ∈ addNew l xs ↔ x ∈ l ∨ x ∈ xs := by
  unfold addNew
  exact foldl_addNew_mem

theorem mem_closeIter_of_mem {next : Nat → List Nat} :
    ∀ (f : Nat) {l : List Nat} {x : Nat}, x ∈ l → x ∈ closeIter next f l
  | 0, l, x, h => by simpa [closeIter] using h
  | f + 1, l, x, h => by
    simp only [closeIter]
    split
    · exact h
    · exact mem_closeIter_of_mem f (mem_addNew.2 (Or.inl h))

/-- What `closeIter` adds is got to from what it starts with. -/
theorem closeIter_steps {next : Nat → List Nat} :
    ∀ (f : Nat) {l : List Nat} {y : Nat}, y ∈ closeIter next f l → ∃ x ∈ l, Steps next x y
  | 0, l, y, h => ⟨y, by simpa [closeIter] using h, Steps.refl y⟩
  | f + 1, l, y, h => by
    simp only [closeIter] at h
    split at h
    · exact ⟨y, h, Steps.refl y⟩
    · obtain ⟨x, hx, hs⟩ := closeIter_steps f h
      rcases mem_addNew.1 hx with hx | hx
      · exact ⟨x, hx, hs⟩
      · obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.1 hx
        exact ⟨u, hu, Steps.trans (Steps.single hxu) hs⟩

/-- A list that has each step from what it holds has all that is got to from
it. -/
theorem Steps.mem_of_closed {next : Nat → List Nat} {L : List Nat}
    (hc : ∀ x ∈ L, ∀ y ∈ next x, y ∈ L) {x y : Nat} (hs : Steps next x y) (hx : x ∈ L) : y ∈ L := by
  induction hs with
  | refl => exact hx
  | tail _ hz ih => exact hc _ ih _ hz

theorem Prog.mem_reach_self (p : Prog) (next : Nat → List Nat) (v : Nat) : v ∈ p.reach next v :=
  mem_closeIter_of_mem _ (List.mem_singleton.2 rfl)

theorem Prog.reach_closed {p : Prog} {next : Nat → List Nat} (h : p.closedUnder next = true) {v : Nat}
    (hv : v < p.ops.length) : ∀ x ∈ p.reach next v, ∀ y ∈ next x, y ∈ p.reach next v := by
  unfold Prog.closedUnder at h
  have := List.all_eq_true.1 h v (List.mem_range.2 hv)
  intro x hx y hy
  have hx' := List.all_eq_true.1 this x hx
  exact List.contains_iff_mem.1 (List.all_eq_true.1 hx' y hy)

/-- Each step from a value of the program has its closure in the value's. -/
theorem Prog.reach_sub {p : Prog} {next : Nat → List Nat} (h : p.closedUnder next = true) {v : Nat}
    (hv : v < p.ops.length) {u : Nat} (hu : u ∈ p.reach next v) : ∀ w ∈ p.reach next u, w ∈ p.reach next v := by
  intro w hw
  obtain ⟨x, hx, hs⟩ := closeIter_steps _ hw
  rw [List.mem_singleton] at hx
  subst hx
  exact Steps.mem_of_closed (p.reach_closed h hv) hs hu

/-! ## The catalog: what the analyzer is told of an event, and what zerolog does

The ghost reads what a call does from zerolog's source (`Entry.effect`). The
walk reads what `Classify` says (`Entry.expected`). These three facts, over the
whole catalog, are where they meet. -/

/-- A call that `Classify` says sets the context of an event is `Event.Ctx`,
which sets it on the event it runs on and returns that event
(`event.go:499-504`). -/
theorem catalog_ctxCall :
    ∀ e ∈ catalog, e.expected.kind = .source → e.expected.recv = .event →
      e.recv = .event ∧ e.effect = .setsSlot true := by
  decide +kernel

/-- A method of `Event` that returns its receiver, as zerolog's source says, is
one that `Classify` says returns the event it runs on. -/
theorem catalog_same_expected :
    ∀ e ∈ catalog, e.recv = .event → (e.effect = .returnsSelf ∨ e.effect = .setsSlot true) →
      e.expected.recv = .event ∧ e.expected.sameAsRecv = true := by
  decide +kernel

/-- A method that `Classify` says returns the event it runs on returns its
receiver. -/
theorem catalog_expected_same :
    ∀ e ∈ catalog, e.expected.recv = .event → e.expected.sameAsRecv = true →
      e.recv = .event ∧ (e.effect = .returnsSelf ∨ e.effect = .setsSlot true) := by
  decide +kernel

/-- A method of `Event` that sets a slot in place, as zerolog's source says, is
one that `Classify` says sets the context of the event: `Event.Ctx`. -/
theorem catalog_sets_ctxCall :
    ∀ e ∈ catalog, e.recv = .event → e.effect = .setsSlot true →
      e.expected.kind = .source ∧ e.expected.recv = .event := by
  decide +kernel

/-- `Event.Ctx` given the context in scope gives an event that has context, or
a nil event. -/
theorem catalog_ctx_ok :
    ∀ e ∈ catalog, e.recv = .event → e.effect = .setsSlot true →
      ∀ v ∈ Val.all, ((e.results false v).getD v).ok Sources.all := by
  decide +kernel

/-! ## The programs the theorem is for -/

/-- `x` is a Phi or an instruction of block `b`. -/
def Block.has (blk : Block) (x : Nat) : Bool := blk.phis.contains x || blk.instrs.contains x

/-- What `inPlace_sound` asks of the program, beyond `Prog.wf`.

* Nil events, calls and Phis: no memory, no closure, no func literal.
* No loop: each block leads only to blocks after it. Then a run enters each
  block once, so an event is made once, and a value is defined once. A loop
  is where the walk drops a path that it must keep: #423.
* A block before another leads to it, as SSA has it: the walk goes back
  through the blocks before, and a run forward through the blocks after.
* Each value is a Phi or an instruction of one block, once, and what it reads
  is defined in that block or one before it, as SSA has it.
* `eventOrigin` ends within as many steps as the program has values, and the
  closures that the walk and `Prog.mayNil` read are all found. -/
def Prog.wfPlace (p : Prog) : Bool :=
  p.wf &&
  p.ops.all (fun
    | .nilConst => true
    | .call _ _ _ => true
    | .phi _ => true
    | _ => false) &&
  (List.range p.ops.length).all (fun v => (List.range p.blocks.length).any fun b => (p.blocks[b]?).any (·.has v)) &&
  (List.range p.blocks.length).all (fun b => (p.blocks[b]?).all fun blk =>
    blk.succs.all (decide <| b < ·) &&
    blk.preds.all (fun q => decide (q < b) && (p.blocks[q]?).any (·.succs.contains b)) &&
    decide (blk.phis ++ blk.instrs).Nodup &&
    (blk.phis ++ blk.instrs).all (p.defBlk · == b) &&
    blk.phis.all (fun φ =>
      match p.ops[φ]? with
      | some (.phi edges) =>
        edges.length == blk.preds.length &&
          (List.range edges.length).all fun j =>
            match edges[j]?, blk.preds[j]? with
            | some e, some q => decide (p.defBlk e ≤ q)
            | _, _ => false
      | _ => false) &&
    blk.instrs.all (fun x =>
      match p.ops[x]? with
      | some (.call _ (some y) _) => decide (p.defBlk y ≤ b)
      | _ => true)) &&
  (List.range p.ops.length).all (fun v => (p.sameRecv (p.originOf p.ops.length v)).isNone) &&
  p.closedUnder p.evNext && p.closedUnder p.nilNext

/-! ## A run with events -/

/-- `f` with the value at `k` set to `v`. -/
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun k' => if k' = k then v else f k'

/-- What a run keeps of the events, beside the values (`St`).

* `org v`: the event that the value `v` is, by its origin, the call that made
  it, or none for a nil event.
* `heap a`: the state of the event `a`, which `Ctx` calls change in place.
* `clean a`: no `Ctx` call given a fresh context has run on `a`. -/
structure Ghost where
  org : Nat → Option Nat
  heap : Nat → Val
  clean : Nat → Bool

def Ghost.init : Ghost := ⟨fun _ => none, fun _ => .nil, fun _ => true⟩

/-- A method of `Event` that returns the event it runs on, as zerolog's source
says. -/
def Entry.keepsEvent (e : Entry) : Bool :=
  e.recv == .event && (e.effect == .returnsSelf || e.effect == .setsSlot true)

/-- What the call `x` does to the events, as zerolog does it, given the log
after it. A method that returns the event it runs on gives that event, and
`Event.Ctx` sets its context in place, unless the receiver is nil
(`event.go:499-504`). `Event.Discard` gives nil. Any other call that gives a
value gives an event of its own, in the state that its value has. -/
def Prog.ghostCall (p : Prog) (x : Nat) (log' : Log Val) (g : Ghost) : Ghost :=
  match p.ops[x]? with
  | some .nilConst => { g with org := upd g.org x none }
  | some (.call ei recv fresh) =>
    match catalog[ei]? with
    | none => g
    | some e =>
      match recv, e.keepsEvent with
      | some y, true =>
        match g.org y with
        | some a =>
          if e.effect = .setsSlot true then
            { org := upd g.org x (some a),
              heap := upd g.heap a ((e.results fresh (g.heap a)).getD (g.heap a)),
              clean := if fresh then upd g.clean a false else g.clean }
          else { g with org := upd g.org x (some a) }
        | none => { g with org := upd g.org x none }
      | _, _ =>
        if e.effect = .returnsNil then { g with org := upd g.org x none }
        else if (lookup log' x).isSome then
          { org := upd g.org x (some x), heap := upd g.heap x ((lookup log' x).getD .nil),
            clean := upd g.clean x true }
        else g
  | _ => g

/-- The edge of the Phi `x` that the block `bt` is entered by from `prev`. -/
def Prog.phiEdge (p : Prog) (bt : Block) (prev x : Nat) : Option Nat :=
  match p.ops[x]? with
  | some (.phi edges) => edges[bt.preds.idxOf prev]?
  | _ => none

/-- Entering `bt` from `prev`: each Phi is the event of its edge, read before
the block, when the edge has a value (`Prog.phiEntries`). -/
def Prog.ghostEnter (p : Prog) (bt : Block) (prev : Nat) (log : Log Val) (g : Ghost) : Ghost :=
  { g with org := fun v =>
      if bt.phis.contains v then
        match p.phiEdge bt prev v with
        | some c => if (lookup log c).isSome then g.org c else g.org v
        | none => g.org v
      else g.org v }

/-- The ghost after the step from `s` to `t`. -/
def Prog.gstep (p : Prog) (s t : St) (g : Ghost) : Ghost :=
  match p.blocks[s.blk]? with
  | none => g
  | some b =>
    match b.instrs[s.idx]? with
    | some x => p.ghostCall x t.log g
    | none =>
      match p.blocks[t.blk]? with
      | some bt => p.ghostEnter bt s.blk s.log g
      | none => g

/-- Every state a run of `p` can be in, with the events. -/
inductive GReach (p : Prog) : St → Ghost → Prop where
  | init (iv orc : List Nat) : GReach p (p.initSt iv orc) Ghost.init
  | step {s t : St} {g : Ghost} : GReach p s g → t ∈ p.step s → GReach p t (p.gstep s t g)

theorem GReach.reach {p : Prog} {s : St} {g : Ghost} (h : GReach p s g) : Reach p s := by
  induction h with
  | init iv orc => exact Reach.init iv orc
  | step _ ht ih => exact Reach.step ih ht

/-- What a terminator on `r` logs: the state of the event that `r` is, or
nothing, for a nil event. An event that `Event.Discard` disabled writes
nothing, but `msg` runs the hooks of the Logger on it first, with its state
(zerolog `event.go:150-153`, before `write` checks the level at `:85`), so it
is logged here too (`inPlace_ctxOnOwnDiscard_reported`, #442). -/
def Ghost.logged (g : Ghost) (r : Nat) : Val :=
  match g.org r with
  | some a => g.heap a
  | none => .nil

/-! ## Facts about the log -/

theorem lookup_append (l m : Log Val) (y : Nat) : lookup (l ++ m) y = (lookup m y).or (lookup l y) := by
  unfold lookup
  rw [List.reverse_append, List.find?_append]
  cases h : List.find? (fun e => e.1 == y) m.reverse <;> simp

theorem lookup_snoc (l : Log Val) (x y : Nat) (w : Val) :
    lookup (l ++ [(x, w)]) y = if y = x then some w else lookup l y := by
  rw [lookup_append]
  by_cases h : y = x
  · subst h; simp [lookup]
  · have hl : lookup [(x, w)] y = none := by
      unfold lookup
      simp only [List.reverse_singleton, List.find?_singleton]
      have : (x == y) = false := by simp; omega
      simp [this]
    rw [hl]; simp [h]

/-- `v` has a value in the log. -/
def Defined (log : Log Val) (v : Nat) : Prop := (lookup log v).isSome

/-! ## What `Prog.wfPlace` gives -/

section wfPlace

variable {p : Prog}

theorem Prog.wfPlace_wf (h : p.wfPlace = true) : p.wf = true := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1

theorem Prog.wfPlace_op (h : p.wfPlace = true) {x : Nat} {op : Op} (hx : p.ops[x]? = some op) :
    op = .nilConst ∨ (∃ ei recv fresh, op = .call ei recv fresh) ∨ ∃ edges, op = .phi edges := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.1.1.1.2 op (List.mem_of_getElem? hx)
  cases op <;> simp_all

theorem Prog.wfPlace_placed (h : p.wfPlace = true) {v : Nat} (hv : v < p.ops.length) :
    ∃ (b : Nat) (blk : Block), p.blocks[b]? = some blk ∧ blk.has v = true := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.1.1.2 v (List.mem_range.2 hv)
  obtain ⟨b, hb, hblk⟩ := List.any_eq_true.1 this
  cases hbb : p.blocks[b]? with
  | none => simp [hbb] at hblk
  | some blk => exact ⟨b, blk, hbb, by simpa [hbb] using hblk⟩

theorem Prog.wfPlace_block (h : p.wfPlace = true) {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk) :
    (∀ t ∈ blk.succs, b < t) ∧ (∀ q ∈ blk.preds, q < b) ∧ (blk.phis ++ blk.instrs).Nodup ∧
    (∀ x ∈ blk.phis ++ blk.instrs, p.defBlk x = b) ∧
    (∀ φ ∈ blk.phis, ∃ edges, p.ops[φ]? = some (.phi edges) ∧ edges.length = blk.preds.length ∧
      ∀ (j e q : Nat), edges[j]? = some e → blk.preds[j]? = some q → p.defBlk e ≤ q) ∧
    (∀ x ∈ blk.instrs, ∀ (ei y : Nat) (fresh : Bool), p.ops[x]? = some (.call ei (some y) fresh) → p.defBlk y ≤ b) := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h
  have hlt : b < p.blocks.length := by
    have := List.getElem?_eq_some_iff.1 hb; exact this.1
  have := List.all_eq_true.1 h.1.1.1.2 b (List.mem_range.2 hlt)
  simp only [hb, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨hs, hp⟩, hnd⟩, hdb⟩, hphi⟩, hrecv⟩ := this
  refine ⟨fun t ht => by simpa using List.all_eq_true.1 hs t ht,
    fun q hq => by
      have := List.all_eq_true.1 hp q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1, hnd,
    fun x hx => by simpa using List.all_eq_true.1 hdb x hx, ?_, ?_⟩
  · intro φ hφ
    have := List.all_eq_true.1 hphi φ hφ
    cases hop : p.ops[φ]? with
    | none => simp [hop] at this
    | some op =>
      cases op with
      | phi edges =>
        simp only [hop, Bool.and_eq_true, beq_iff_eq] at this
        refine ⟨edges, rfl, this.1, ?_⟩
        intro j e q he hq
        have hj : j < edges.length := (List.getElem?_eq_some_iff.1 he).1
        have := List.all_eq_true.1 this.2 j (List.mem_range.2 hj)
        simpa [he, hq] using this
      | _ => simp [hop] at this
  · intro x hx ei y fresh hop
    have := List.all_eq_true.1 hrecv x hx
    simpa [hop] using this

theorem Prog.wfPlace_origin (h : p.wfPlace = true) {v : Nat} (hv : v < p.ops.length) :
    p.sameRecv (p.originOf p.ops.length v) = none := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.2 v (List.mem_range.2 hv)
  simpa using this

theorem Prog.wfPlace_evClosed (h : p.wfPlace = true) : p.closedUnder p.evNext = true := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem Prog.wfPlace_nilClosed (h : p.wfPlace = true) : p.closedUnder p.nilNext = true := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h; exact h.2

theorem Prog.mem_succsOf {b t : Nat} {blk : Block} (hb : p.blocks[b]? = some blk) (ht : t ∈ blk.succs) :
    t ∈ p.succsOf b := by
  simp [Prog.succsOf, hb, ht]

theorem Prog.succsOf_spec {b t : Nat} (h : t ∈ p.succsOf b) : ∃ blk, p.blocks[b]? = some blk ∧ t ∈ blk.succs := by
  unfold Prog.succsOf at h
  cases hb : p.blocks[b]? with
  | none => simp [hb] at h
  | some blk => exact ⟨blk, rfl, by simpa [hb] using h⟩

/-- A block before `b` leads to it. -/
theorem Prog.wfPlace_pred (h : p.wfPlace = true) {b q : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    (hq : q ∈ blk.preds) : b ∈ p.succsOf q := by
  unfold Prog.wfPlace at h; simp only [Bool.and_eq_true] at h
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have := List.all_eq_true.1 h.1.1.1.2 b (List.mem_range.2 hlt)
  simp only [hb, Option.all_some, Bool.and_eq_true] at this
  have := List.all_eq_true.1 this.1.1.1.1.2 q hq
  simp only [Bool.and_eq_true] at this
  obtain ⟨blq, hbq, hs⟩ := (Option.any_eq_true _ _).1 this.2
  exact p.mem_succsOf hbq (List.contains_iff_mem.1 hs)

end wfPlace

/-! ## The blocks a run goes through

A run goes forward through the successors of each block, and the walk back
through the predecessors. `Prog.following`, which the analyzer reads a block
that can run after another from, finds every block that a path enters: a path
with no loop passes each block once at most. -/

/-- `y` is got to from `x` in `n` steps of `next`. -/
inductive StepsN (next : Nat → List Nat) : Nat → Nat → Nat → Prop where
  | refl (x : Nat) : StepsN next 0 x x
  | head {n x y z : Nat} : y ∈ next x → StepsN next n y z → StepsN next (n + 1) x z

theorem StepsN.snoc {next : Nat → List Nat} :
    ∀ {n x y z : Nat}, StepsN next n x y → z ∈ next y → StepsN next (n + 1) x z
  | _, _, _, _, .refl _, hz => .head hz (.refl _)
  | _, _, _, _, .head hy hs, hz => .head hy (hs.snoc hz)

theorem Steps.stepsN {next : Nat → List Nat} {x y : Nat} (h : Steps next x y) : ∃ n, StepsN next n x y := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ hz ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.snoc hz⟩

theorem foldl_addNew_length_le :
    ∀ (xs l : List Nat), l.length ≤ (xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) l).length
  | [], _ => Nat.le_refl _
  | y :: ys, l => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (foldl_addNew_length_le ys _)
    split <;> simp

/-- A round of `closeIter` that adds nothing had each step already. -/
theorem addNew_sub {l xs : List Nat} (h : (addNew l xs).length = l.length) : ∀ x ∈ xs, x ∈ l := by
  unfold addNew at h
  induction xs generalizing l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons] at h
    by_cases hy : y ∈ l
    · simp only [hy, ↓reduceIte] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · exact ih h x hx
    · simp only [hy, ↓reduceIte] at h
      have := foldl_addNew_length_le ys (l ++ [y])
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- `closeIter` has what `next` gets to from what it starts with, in as many
steps as it has rounds. -/
theorem closeIter_complete {next : Nat → List Nat} :
    ∀ (f : Nat) {l : List Nat} {n x y : Nat}, x ∈ l → StepsN next n x y → n ≤ f → y ∈ closeIter next f l
  | 0, l, n, x, y, hx, hs, hn => by
    cases hs with
    | refl => simpa [closeIter] using hx
    | head => omega
  | f + 1, l, n, x, y, hx, hs, hn => by
    simp only [closeIter]
    split
    · rename_i heq
      have hcl : ∀ u ∈ l, ∀ v ∈ next u, v ∈ l := fun u hu v hv =>
        addNew_sub heq v (List.mem_flatMap.2 ⟨u, hu, hv⟩)
      clear hn
      induction hs with
      | refl => exact hx
      | head hy _ ih => exact ih (hcl _ hx _ hy)
    · cases hs with
      | refl => exact mem_closeIter_of_mem f (mem_addNew.2 (Or.inl hx))
      | head hy hs' =>
        exact closeIter_complete f (mem_addNew.2 (Or.inr (List.mem_flatMap.2 ⟨x, hx, hy⟩))) hs' (by omega)

section blocks

variable {p : Prog}

/-- With no loop, a path of `n + 1` steps from `x` passes `n + 1` blocks from
`x` on. -/
theorem Prog.stepsN_bound (hwf : p.wfPlace = true) :
    ∀ (n : Nat) {x y : Nat}, StepsN p.succsOf (n + 1) x y → x + n < p.blocks.length
  | n, x, y, .head hy hs => by
    obtain ⟨blk, hb, ht⟩ := p.succsOf_spec hy
    have hx : x < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
    have hlt := (p.wfPlace_block hwf hb).1 _ ht
    cases n with
    | zero => simpa using hx
    | succ m =>
      have := Prog.stepsN_bound hwf m hs
      omega

/-- `Prog.following m` has every block that a path from a successor of `m`
enters. -/
theorem Prog.mem_following (hwf : p.wfPlace = true) {m c b : Nat} (hc : c ∈ p.succsOf m)
    (hs : Steps p.succsOf c b) : b ∈ p.following m := by
  obtain ⟨n, hn⟩ := hs.stepsN
  have hle : n ≤ p.blocks.length + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      have := Prog.stepsN_bound hwf k hn
      omega
  unfold Prog.following
  exact closeIter_complete _ hc hn hle

/-- The point before the `i`th instruction of `b` can run after the
instruction at `m` (`Prog.afterPt`) when a path from a successor of its block
enters `b`. -/
theorem Prog.afterPt_of_steps (hwf : p.wfPlace = true) {m : Nat × Nat} {b i c : Nat}
    (hc : c ∈ p.succsOf m.1) (hs : Steps p.succsOf c b) : p.afterPt m b i = true := by
  unfold Prog.afterPt
  simp [p.mem_following hwf hc hs]

/-- What `Prog.following` has is got to from a successor. -/
theorem Prog.following_steps {m b : Nat} (h : b ∈ p.following m) : ∃ c ∈ p.succsOf m, Steps p.succsOf c b :=
  closeIter_steps _ h

theorem StepsN.mono {next next' : Nat → List Nat} (h : ∀ x y, y ∈ next x → y ∈ next' x) :
    ∀ {n x y : Nat}, StepsN next n x y → StepsN next' n x y
  | _, _, _, .refl x => .refl x
  | _, _, _, .head hy hs => .head (h _ _ hy) (StepsN.mono h hs)

/-- `Prog.reachAvoiding d` has each block after one of it, but `d`. -/
theorem Prog.reachAvoiding_step (hwf : p.wfPlace = true) {d c t : Nat} (hc : c ∈ p.reachAvoiding d)
    (ht : t ∈ p.succsOf c) (htd : t ≠ d) : t ∈ p.reachAvoiding d := by
  obtain ⟨x, hx, hs⟩ := closeIter_steps _ hc
  rw [List.mem_singleton] at hx
  subst hx
  have hs' : Steps (fun c => (p.succsOf c).filter (· != d)) 0 t :=
    Steps.tail hs (List.mem_filter.2 ⟨ht, by simpa using htd⟩)
  obtain ⟨n, hn⟩ := hs'.stepsN
  have hle : n ≤ p.blocks.length + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      have := Prog.stepsN_bound hwf k (hn.mono fun _ _ h => (List.mem_filter.1 h).1)
      omega
  exact closeIter_complete _ (List.mem_singleton.2 rfl) hn hle

theorem Prog.nonNilAt_spec {v b : Nat} (h : p.nonNilAt v b = true) :
    ∃ d bd, p.blocks[d]? = some bd ∧ bd.nonNil = some v ∧ d ≠ 0 ∧ b ∉ p.reachAvoiding d := by
  unfold Prog.nonNilAt at h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at hd
  obtain ⟨h1, h2⟩ := hd
  cases hbd : p.blocks[d]? with
  | none => simp [hbd] at h1
  | some bd =>
    simp only [hbd, Option.any_some, beq_iff_eq] at h1
    unfold Prog.dominates at h2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h2
    exact ⟨d, bd, hbd, h1, h2.1, by simpa using h2.2⟩

/-- The entry is dominated by no block, so no nil check holds there. -/
theorem Prog.nonNilAt_entry {v : Nat} : p.nonNilAt v 0 = false := by
  cases h : p.nonNilAt v 0 with
  | false => rfl
  | true =>
    obtain ⟨d, _, _, _, _, hnot⟩ := p.nonNilAt_spec h
    exact absurd (mem_closeIter_of_mem _ (List.mem_singleton.2 rfl)) hnot

/-- A nil check that holds in a block after `b` holds in `b`, or is the check
of that block itself. -/
theorem Prog.nonNilAt_enter (hwf : p.wfPlace = true) {v b t : Nat} (ht : t ∈ p.succsOf b)
    (h : p.nonNilAt v t = true) :
    p.nonNilAt v b = true ∨ ∃ bt, p.blocks[t]? = some bt ∧ bt.nonNil = some v := by
  obtain ⟨d, bd, hbd, hnn, hd0, hnot⟩ := p.nonNilAt_spec h
  by_cases htd : t = d
  · subst htd; exact Or.inr ⟨bd, hbd, hnn⟩
  · left
    have hb : b ∉ p.reachAvoiding d := fun hm => hnot (p.reachAvoiding_step hwf hm ht htd)
    have hdl : d < p.blocks.length := (List.getElem?_eq_some_iff.1 hbd).1
    unfold Prog.nonNilAt
    refine List.any_eq_true.2 ⟨d, List.mem_range.2 hdl, ?_⟩
    simp [hbd, hnn, Prog.dominates, hd0, hb]

end blocks

/-! ## The events a value can be, and the order of the blocks -/

section static

variable {p : Prog}

theorem Prog.sameRecv_call {x y : Nat} (h : p.sameRecv x = some y) :
    ∃ ei fresh e, p.ops[x]? = some (.call ei (some y) fresh) ∧ catalog[ei]? = some e ∧
      e.expected.recv = .event ∧ e.expected.sameAsRecv = true := by
  unfold Prog.sameRecv at h
  split at h
  · rename_i ei r fresh hop
    split at h
    · rename_i e he
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨ei, fresh, e, hop, he, hc.1, hc.2⟩
      · simp at h
    · simp at h
  · simp at h

theorem Prog.sameRecv_none_of_ops {x : Nat} (h : p.ops[x]? = none) : p.sameRecv x = none := by
  simp [Prog.sameRecv, h]

theorem Prog.sameRecv_lt {x y : Nat} (h : p.sameRecv x = some y) : x < p.ops.length := by
  obtain ⟨_, _, _, hop, _⟩ := p.sameRecv_call h
  exact (List.getElem?_eq_some_iff.1 hop).1

theorem Prog.originOf_of_none {v : Nat} (h : p.sameRecv v = none) : ∀ f, p.originOf f v = v
  | 0 => rfl
  | _ + 1 => by simp [Prog.originOf, h]

theorem Prog.originOf_terminal (hwf : p.wfPlace = true) (v : Nat) :
    p.sameRecv (p.originOf p.ops.length v) = none := by
  by_cases hv : v < p.ops.length
  · exact p.wfPlace_origin hwf hv
  · have : p.ops[v]? = none := List.getElem?_eq_none (by omega)
    rw [p.originOf_of_none (p.sameRecv_none_of_ops this)]
    exact p.sameRecv_none_of_ops this

/-- `w` is `c` back through methods that return their receiver. -/
inductive Prog.Chain (p : Prog) : Nat → Nat → Prop where
  | refl (c : Nat) : p.Chain c c
  | head {c y w : Nat} : p.sameRecv c = some y → p.Chain y w → p.Chain c w

theorem Prog.Chain.snoc {c w y : Nat} (h : p.Chain c w) (hy : p.sameRecv w = some y) : p.Chain c y := by
  induction h with
  | refl c => exact Prog.Chain.head hy (Prog.Chain.refl y)
  | head hcy _ ih => exact Prog.Chain.head hcy (ih hy)

theorem Prog.Chain.originOf_eq {c w : Nat} (h : p.Chain c w) (hw : p.sameRecv w = none) :
    ∀ f, p.sameRecv (p.originOf f c) = none → p.originOf f c = w := by
  induction h with
  | refl c => intro f _; exact p.originOf_of_none hw f
  | head hcy _ ih =>
    intro f hf
    cases f with
    | zero => simp [Prog.originOf, hcy] at hf
    | succ f =>
      simp only [Prog.originOf, hcy] at hf ⊢
      exact ih hw f hf

theorem Prog.originOf_succ {v : Nat} :
    ∀ f, p.sameRecv (p.originOf f v) = none → p.originOf (f + 1) v = p.originOf f v := by
  intro f
  induction f generalizing v with
  | zero => intro h; simp [Prog.originOf] at h ⊢; simp [h]
  | succ f ih =>
    intro h
    cases hv : p.sameRecv v with
    | none => simp [Prog.originOf, hv]
    | some r =>
      simp only [Prog.originOf, hv] at h ⊢
      exact ih h

/-- A method that returns its receiver is the same event as it, back to the
same origin. -/
theorem Prog.originOf_same (hwf : p.wfPlace = true) {x y : Nat} (h : p.sameRecv x = some y) :
    p.originOf p.ops.length x = p.originOf p.ops.length y := by
  have hx := p.sameRecv_lt h
  have ht := p.originOf_terminal hwf x
  obtain ⟨n, hn⟩ : ∃ n, p.ops.length = n + 1 := ⟨p.ops.length - 1, by omega⟩
  rw [hn] at ht ⊢
  simp only [Prog.originOf, h] at ht ⊢
  exact (p.originOf_succ n ht).symm

theorem Prog.originOf_self {v : Nat} (h : p.sameRecv v = none) : p.originOf p.ops.length v = v :=
  p.originOf_of_none h _

/-- The Phi that `phiOf` finds is the origin of the value. -/
theorem Prog.phiOf_eq {v ψ : Nat} (h : p.phiOf v = some ψ) :
    p.originOf p.ops.length v = ψ ∧ ∃ edges, p.ops[ψ]? = some (.phi edges) := by
  dsimp only [Prog.phiOf] at h
  split at h
  · rename_i edges hop
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, edges, hop⟩
  · simp at h

theorem Prog.phiOf_of_phi {v ψ : Nat} {edges : List Nat} (ho : p.originOf p.ops.length v = ψ)
    (hψ : p.ops[ψ]? = some (.phi edges)) : p.phiOf v = some ψ := by
  dsimp only [Prog.phiOf]
  rw [ho, hψ]

/-- A step back that `stepOf` takes is down the chain of methods to the origin,
and from there through the edges of the Phi it is. -/
theorem Prog.steps_split (hwf : p.wfPlace = true) {c w : Nat} (h : Steps p.evNext c w) :
    p.Chain c w ∨ ∃ edges e, p.ops[p.originOf p.ops.length c]? = some (.phi edges) ∧ e ∈ edges ∧
      p.isNil e = false ∧ Steps p.evNext e w := by
  induction h with
  | refl => exact Or.inl (Prog.Chain.refl c)
  | @tail w' w _ hw ih =>
    rcases ih with hc | ⟨edges, e, hψ, he, hne, hs⟩
    · unfold Prog.evNext at hw
      cases hs : p.sameRecv w' with
      | some y =>
        simp only [hs, List.mem_singleton] at hw
        subst hw
        exact Or.inl (hc.snoc hs)
      | none =>
        simp only [hs] at hw
        have ho := hc.originOf_eq hs _ (p.originOf_terminal hwf c)
        split at hw
        · rename_i edges hop
          obtain ⟨hw1, hw2⟩ := List.mem_filter.1 hw
          refine Or.inr ⟨edges, w, ?_, hw1, by simpa using hw2, Steps.refl w⟩
          rw [ho]; exact hop
        · simp at hw
    · exact Or.inr ⟨edges, e, hψ, he, hne, Steps.tail hs hw⟩

/-- Where a value is defined, by `Prog.wfPlace`. -/
theorem Prog.defBlk_of_has (hwf : p.wfPlace = true) {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    {x : Nat} (hx : blk.has x = true) : p.defBlk x = b := by
  have := (p.wfPlace_block hwf hb).2.2.2.1 x
  apply this
  unfold Block.has at hx
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hx
  exact List.mem_append.2 hx

theorem Prog.placed_at (hwf : p.wfPlace = true) {x : Nat} (hx : x < p.ops.length) :
    ∃ blk, p.blocks[p.defBlk x]? = some blk ∧ blk.has x = true := by
  obtain ⟨b, blk, hb, hh⟩ := p.wfPlace_placed hwf hx
  rw [p.defBlk_of_has hwf hb hh]
  exact ⟨blk, hb, hh⟩

/-- A Phi is a Phi of the block it is in, not an instruction of it. -/
theorem Prog.phi_in_phis (hwf : p.wfPlace = true) {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk)
    {x : Nat} {edges : List Nat} (hop : p.ops[x]? = some (.phi edges)) (hx : blk.has x = true) :
    x ∈ blk.phis := by
  unfold Block.has at hx
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hx
  rcases hx with hx | hx
  · exact hx
  · have hcore := p.wf_core (p.wfPlace_wf hwf)
    unfold Prog.wfCore at hcore
    simp only [Bool.and_eq_true] at hcore
    have := List.all_eq_true.1 hcore.1.2 blk (List.mem_of_getElem? hb)
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.2 x hx
    simp [hop] at this

/-- An edge of a Phi is defined in a block before the Phi's. -/
theorem Prog.defBlk_edge_lt (hwf : p.wfPlace = true) {x : Nat} {edges : List Nat}
    (hop : p.ops[x]? = some (.phi edges)) {e : Nat} (he : e ∈ edges) : p.defBlk e < p.defBlk x := by
  have hx : x < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  obtain ⟨blk, hb, hh⟩ := p.placed_at hwf hx
  have hphis := p.phi_in_phis hwf hb hop hh
  obtain ⟨edges', hop', hlen, hord⟩ := (p.wfPlace_block hwf hb).2.2.2.2.1 x hphis
  rw [hop] at hop'
  cases hop'
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  have hjp : j < blk.preds.length := by omega
  have := hord j e (blk.preds[j]) (by rw [List.getElem?_eq_getElem hj, hje]) (List.getElem?_eq_getElem hjp)
  have := (p.wfPlace_block hwf hb).2.1 (blk.preds[j]) (List.getElem_mem hjp)
  omega

/-- The receiver of a method is defined in its block or one before. -/
theorem Prog.defBlk_recv_le (hwf : p.wfPlace = true) {x y : Nat} (h : p.sameRecv x = some y) :
    p.defBlk y ≤ p.defBlk x := by
  obtain ⟨ei, fresh, e, hop, _⟩ := p.sameRecv_call h
  have hx : x < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  obtain ⟨blk, hb, hh⟩ := p.placed_at hwf hx
  have hin : x ∈ blk.instrs := by
    unfold Block.has at hh
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
    rcases hh with hh | hh
    · obtain ⟨edges, hop', _⟩ := (p.wfPlace_block hwf hb).2.2.2.2.1 x hh
      rw [hop] at hop'; cases hop'
    · exact hh
  exact (p.wfPlace_block hwf hb).2.2.2.2.2 x hin ei y fresh hop

/-- A step back never goes to a later block. -/
theorem Prog.steps_defBlk (hwf : p.wfPlace = true) {u w : Nat} (h : Steps p.evNext u w) :
    p.defBlk w ≤ p.defBlk u := by
  induction h with
  | refl => exact Nat.le_refl _
  | @tail w' w _ hw ih =>
    unfold Prog.evNext at hw
    cases hs : p.sameRecv w' with
    | some y =>
      simp only [hs, List.mem_singleton] at hw
      subst hw
      exact Nat.le_trans (p.defBlk_recv_le hwf hs) ih
    | none =>
      simp only [hs] at hw
      split at hw
      · rename_i edges hop
        exact Nat.le_trans (Nat.le_of_lt (p.defBlk_edge_lt hwf hop (List.mem_filter.1 hw).1)) ih
      · simp at hw

/-! ### The events a value can be -/

theorem Prog.mem_sources_self {o : Nat} (h : p.isOrigin o = true) : o ∈ p.sources o :=
  List.mem_filter.2 ⟨p.mem_reach_self _ o, h⟩

theorem Prog.evReach_step (hwf : p.wfPlace = true) {x y : Nat} (hx : x < p.ops.length)
    (hy : y ∈ p.evNext x) : ∀ w ∈ p.evReach y, w ∈ p.evReach x := by
  have hc := p.wfPlace_evClosed hwf
  have hyx : y ∈ p.evReach x := p.reach_closed hc hx x (p.mem_reach_self _ x) y hy
  exact p.reach_sub hc hx hyx

theorem Prog.sources_step (hwf : p.wfPlace = true) {x y : Nat} (hx : x < p.ops.length)
    (hy : y ∈ p.evNext x) {o : Nat} (ho : o ∈ p.sources y) : o ∈ p.sources x := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ho
  exact List.mem_filter.2 ⟨p.evReach_step hwf hx hy o h1, h2⟩

theorem Prog.sameRecv_evNext {x y : Nat} (h : p.sameRecv x = some y) : y ∈ p.evNext x := by
  simp [Prog.evNext, h]

theorem Prog.phi_evNext {x : Nat} {edges : List Nat} (hop : p.ops[x]? = some (.phi edges)) {e : Nat}
    (he : e ∈ edges) (hne : p.isNil e = false) : e ∈ p.evNext x := by
  have : p.sameRecv x = none := by simp [Prog.sameRecv, hop]
  simp only [Prog.evNext, this, hop]
  exact List.mem_filter.2 ⟨he, by simp [hne]⟩

theorem Prog.mayNil_self {v : Nat} (h : p.isNil v = true ∨ p.givesNil v = true) : p.mayNil v = true := by
  unfold Prog.mayNil
  exact List.any_eq_true.2 ⟨v, p.mem_reach_self _ v, by simpa [Bool.or_eq_true] using h⟩

theorem Prog.mayNil_step (hwf : p.wfPlace = true) {x y : Nat} (hx : x < p.ops.length)
    (hy : y ∈ p.nilNext x) (h : p.mayNil y = true) : p.mayNil x = true := by
  unfold Prog.mayNil at h ⊢
  obtain ⟨w, hw, hn⟩ := List.any_eq_true.1 h
  have hc := p.wfPlace_nilClosed hwf
  have hyx : y ∈ p.reach p.nilNext x := p.reach_closed hc hx x (p.mem_reach_self _ x) y hy
  exact List.any_eq_true.2 ⟨w, p.reach_sub hc hx hyx w hw, hn⟩

theorem Prog.sameRecv_nilNext {x y : Nat} (h : p.sameRecv x = some y) : y ∈ p.nilNext x := by
  simp [Prog.nilNext, h]

theorem Prog.phi_nilNext {x : Nat} {edges : List Nat} (hop : p.ops[x]? = some (.phi edges)) {e : Nat}
    (he : e ∈ edges) : e ∈ p.nilNext x := by
  have : p.sameRecv x = none := by simp [Prog.sameRecv, hop]
  simp only [Prog.nilNext, this, hop]
  exact he

end static

end ZerologLintCtx
