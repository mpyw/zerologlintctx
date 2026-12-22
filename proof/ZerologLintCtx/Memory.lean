import ZerologLintCtx.Adequate

/-!
# What a read of memory sees is what the walk back finds

A load gives the value that the last store to its place left. The tracer does
not run the program: it walks back from the load, along every path, and finds
the stores that may be the last one (`Prog.table`, `Tracer.lean`). This file
proves that the walk finds the store that a run's last store is, on every run:
`MemInv`. The graph then has the load as a Phi of the values of those stores
(`load_fits`), which is what `Prov` asks of it, and `silent_sound` follows for a
program that reads and writes memory.

The facts that the proof stands on are about places:

* `cover_ne_none`: two places that a run names the same cell by are not
  disjoint, so a store that a run makes to the cell that a load reads is a
  store that the walk takes as one that may be it.
* `cover_must_eq`: a store that is taken for one that writes the place on every
  run writes the one cell that the place names, so the walk may end there.
-/

namespace ZerologLintCtx

open Verdict

/-! ## Places and the cells they name -/

/-- The selection `s` names the step `c` of a run. A field is the one field. An
element at a constant is that element, and one at a variable that has one
value is the element that the run gave it. An element at an index that is
computed again on each run may be any. -/
def Sel.Match (iv : List Nat) : Sel → CSel → Prop
  | .fld k, c => c = .f k
  | .elem (.const k), c => c = .e k
  | .elem (.once j), c => c = .e (iv.getD j 0)
  | .elem .many, c => ∃ k, c = .e k

/-- The selections `ss` name the steps `cs`. -/
def Sels.Match (iv : List Nat) : List Sel → List CSel → Prop
  | [], [] => True
  | s :: ss, c :: cs => Sel.Match iv s c ∧ Sels.Match iv ss cs
  | _, _ => False

/-- The cell `l` is one that the place `P` names, for the instances and the
values of the indexes of a run. -/
def Place.Denotes (iv : List Nat) (inst : List (Nat × Nat)) (P : Place) (l : Loc) : Prop :=
  l.root = P.root ∧ instOf inst P.root = some l.obj ∧ Sels.Match iv P.path l.path

theorem Sels.Match.length {iv : List Nat} :
    ∀ {ss : List Sel} {cs : List CSel}, Sels.Match iv ss cs → ss.length = cs.length
  | [], [], _ => rfl
  | s :: ss, c :: cs, h => by
    simp [Sels.Match] at h
    simp [Sels.Match.length h.2]

theorem Sels.Match.append {iv : List Nat} :
    ∀ {ss : List Sel} {cs : List CSel} {s : Sel} {c : CSel},
      Sels.Match iv ss cs → Sel.Match iv s c → Sels.Match iv (ss ++ [s]) (cs ++ [c])
  | [], [], s, c, _, h => by simp [Sels.Match, h]
  | s0 :: ss, c0 :: cs, s, c, h, h' => by
    simp only [Sels.Match] at h
    simp only [List.cons_append, Sels.Match]
    exact ⟨h.1, Sels.Match.append h.2 h'⟩

theorem Cover.meet_ne_none {a b : Cover} (ha : a ≠ .none) (hb : b ≠ .none) : a.meet b ≠ .none := by
  cases a <;> cases b <;> simp_all [Cover.meet]

theorem Sel.cover_ne_none {iv : List Nat} {s o : Sel} {c : CSel}
    (hs : Sel.Match iv s c) (ho : Sel.Match iv o c) : s.cover o ≠ .none := by
  cases s with
  | fld a =>
    cases o with
    | fld b =>
      simp only [Sel.Match] at hs ho
      have : a = b := by rw [hs] at ho; cases ho; rfl
      simp [Sel.cover, Sel.coverWith, this]
    | elem y => simp only [Sel.Match] at hs ho; cases y <;> simp_all
  | elem x =>
    cases o with
    | fld b => cases x <;> simp_all [Sel.Match]
    | elem y =>
      cases x <;> cases y <;> simp_all [Sel.Match, Sel.cover, Sel.coverWith, Ix.cover] <;> split <;> simp

theorem Sels.cover_ne_none {iv : List Nat} :
    ∀ (a b : List Sel) (cs : List CSel) (c0 : Cover),
      c0 ≠ .none → Sels.Match iv a cs → Sels.Match iv b cs →
      (a.zip b).foldl (fun c ab => c.meet (ab.1.cover ab.2)) c0 ≠ .none := by
  intro a
  induction a with
  | nil =>
    intro b cs c0 h0 ha hb
    cases cs with
    | nil => cases b with
      | nil => simpa using h0
      | cons => simp [Sels.Match] at hb
    | cons => simp [Sels.Match] at ha
  | cons s a ih =>
    intro b cs c0 h0 ha hb
    cases cs with
    | nil => simp [Sels.Match] at ha
    | cons c cs =>
      cases b with
      | nil => simp [Sels.Match] at hb
      | cons o b =>
        simp only [Sels.Match] at ha hb
        simp only [List.zip_cons_cons, List.foldl_cons]
        exact ih b cs _ (Cover.meet_ne_none h0 (Sel.cover_ne_none ha.1 hb.1)) ha.2 hb.2

/-- Two places that name one cell are not disjoint. -/
theorem Place.cover_ne_none {iv : List Nat} {inst : List (Nat × Nat)} {S P : Place} {l : Loc}
    (hS : S.Denotes iv inst l) (hP : P.Denotes iv inst l) : S.cover P ≠ .none := by
  obtain ⟨hSr, _, hSm⟩ := hS
  obtain ⟨hPr, _, hPm⟩ := hP
  have hlen := hSm.length.trans hPm.length.symm
  unfold Place.cover Place.coverWith
  have hroot : ¬ (S.root ≠ P.root ∨ P.path.length < S.path.length) := by
    rintro (h | h)
    · exact h (hSr.symm.trans hPr)
    · omega
  simp only [hroot, ↓reduceIte]
  exact Sels.cover_ne_none _ _ _ _ (by simp) hSm hPm

theorem Sel.cover_must_eq {iv : List Nat} {s o : Sel} {c c' : CSel}
    (h : s.cover o = .must) (hs : Sel.Match iv s c) (ho : Sel.Match iv o c') : c = c' := by
  cases s with
  | fld a =>
    cases o with
    | fld b =>
      simp only [Sel.cover, Sel.coverWith] at h
      split at h
      · rename_i hab; simp only [Sel.Match] at hs ho; rw [hs, ho, hab]
      · simp at h
    | elem y => simp [Sel.cover, Sel.coverWith] at h
  | elem x =>
    cases o with
    | fld b => simp [Sel.cover, Sel.coverWith] at h
    | elem y =>
      cases x <;> cases y <;> simp only [Sel.cover, Sel.coverWith, Ix.cover] at h <;> simp only [Sel.Match] at hs ho
      · split at h
        · rename_i hab; rw [hs, ho, hab]
        · simp at h
      · simp at h
      · simp at h
      · simp at h
      · split at h
        · rename_i hab; rw [hs, ho, hab]
        · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h

theorem Cover.meet_eq_must {a b : Cover} (h : a.meet b = .must) : a = .must ∧ b = .must := by
  cases a <;> cases b <;> simp_all [Cover.meet]

theorem Sels.fold_must {a b : List Sel} :
    ∀ (c0 : Cover), (a.zip b).foldl (fun c ab => c.meet (ab.1.cover ab.2)) c0 = .must → c0 = .must := by
  induction a generalizing b with
  | nil => intro c0 h; simpa using h
  | cons x a ih =>
    intro c0 h
    cases b with
    | nil => simpa using h
    | cons y b =>
      simp only [List.zip_cons_cons, List.foldl_cons] at h
      exact (Cover.meet_eq_must (ih _ h)).1

theorem Sels.cover_must_eq {iv : List Nat} :
    ∀ (a b : List Sel) (cs cs' : List CSel) (c0 : Cover), a.length = b.length →
      (a.zip b).foldl (fun c ab => c.meet (ab.1.cover ab.2)) c0 = .must →
      Sels.Match iv a cs → Sels.Match iv b cs' → cs = cs' := by
  intro a
  induction a with
  | nil =>
    intro b cs cs' c0 hl h ha hb
    cases b with
    | nil =>
      cases cs with
      | nil => cases cs' with
        | nil => rfl
        | cons => simp [Sels.Match] at hb
      | cons => simp [Sels.Match] at ha
    | cons => simp at hl
  | cons s a ih =>
    intro b cs cs' c0 hl h ha hb
    cases cs with
    | nil => simp [Sels.Match] at ha
    | cons c cs =>
      cases cs' with
      | nil =>
        cases b with
        | nil => simp at hl
        | cons => simp [Sels.Match] at hb
      | cons c' cs' =>
        cases b with
        | nil => simp at hl
        | cons o b =>
          simp only [Sels.Match] at ha hb
          simp only [List.zip_cons_cons, List.foldl_cons] at h
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have h1 := (Cover.meet_eq_must (Sels.fold_must _ h)).2
          have := Sel.cover_must_eq h1 ha.1 hb.1
          subst this
          rw [ih b cs cs' _ hl h ha.2 hb.2]

/-- A store that is taken for one that writes the place on every run, to a
place that is as long, writes the one cell that the place names. -/
theorem Place.cover_must_eq {iv : List Nat} {inst : List (Nat × Nat)} {S P : Place} {l l' : Loc}
    (hlen : S.path.length = P.path.length) (hc : S.cover P = .must)
    (hS : S.Denotes iv inst l) (hP : P.Denotes iv inst l') : l = l' := by
  obtain ⟨hSr, hSo, hSm⟩ := hS
  obtain ⟨hPr, hPo, hPm⟩ := hP
  unfold Place.cover Place.coverWith at hc
  by_cases hroot : S.root ≠ P.root ∨ P.path.length < S.path.length
  · simp [hroot] at hc
  · simp only [hroot, ↓reduceIte] at hc
    have hr : S.root = P.root := by
      cases Decidable.em (S.root = P.root) with
      | inl h => exact h
      | inr h => exact absurd (Or.inl h) hroot
    have hp := Sels.cover_must_eq _ _ _ _ _ hlen hc hSm hPm
    have ho : l.obj = l'.obj := by
      rw [hr] at hSo; rw [hSo] at hPo; exact Option.some.inj hPo
    cases l; cases l'
    simp only [Loc.mk.injEq]
    simp only at hSr hPr ho hp
    exact ⟨hSr.trans (hr.trans hPr.symm), ho, hp⟩

/-! ## The cell that an address names -/

theorem Prog.evalAddr_denotes (p : Prog) (iv : List Nat) (inst : List (Nat × Nat)) :
    ∀ (f y : Nat) (orc : List Nat) (l : Loc) (orc' : List Nat),
      p.evalAddr iv inst f y orc = some (l, orc') →
      ∃ P, p.placeOf f y = some P ∧ P.Denotes iv inst l := by
  intro f
  induction f with
  | zero => intro y orc l orc' h; simp [Prog.evalAddr] at h
  | succ f ih =>
    intro y orc l orc' h
    unfold Prog.evalAddr at h
    unfold Prog.placeOf
    cases hop : p.ops[y]? with
    | none => simp [hop] at h
    | some op =>
      simp only [hop] at h
      cases op with
      | root known =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o, ho, hl⟩ := h
        simp only [Prod.mk.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        exact ⟨⟨y, []⟩, rfl, rfl, ho, trivial⟩
      | fieldAddr b k =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨l0, orc0⟩, h0, hl⟩ := h
        simp only [Prod.mk.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        obtain ⟨P, hP, hD⟩ := ih b orc l0 orc0 h0
        refine ⟨{ P with path := P.path ++ [.fld k] }, by simp [hP], ?_⟩
        obtain ⟨h1, h2, h3⟩ := hD
        exact ⟨h1, h2, Sels.Match.append h3 (by simp [Sel.Match])⟩
      | indexAddr b ix =>
        simp only at h
        cases h0 : p.evalAddr iv inst f b orc with
        | none => simp [h0] at h
        | some r =>
          obtain ⟨l0, orc0⟩ := r
          simp only [h0] at h
          obtain ⟨P, hP, hD⟩ := ih b orc l0 orc0 h0
          obtain ⟨h1, h2, h3⟩ := hD
          cases ix with
          | const k =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨{ P with path := P.path ++ [.elem (.const k)] }, by simp [hP],
              h1, h2, Sels.Match.append h3 (by simp [Sel.Match])⟩
          | once j =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨{ P with path := P.path ++ [.elem (.once j)] }, by simp [hP],
              h1, h2, Sels.Match.append h3 (by simp [Sel.Match])⟩
          | many =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨{ P with path := P.path ++ [.elem .many] }, by simp [hP],
              h1, h2, Sels.Match.append h3 (by simp [Sel.Match])⟩
      | _ => simp at h

/-! ## The walk -/

theorem Prog.walkFrom_succ {gd : Guards} {p : Prog} {P : Place} {instrs : List Nat} {i x : Nat}
    (rest : List Out) (h : instrs[i]? = some x) :
    p.walkFrom gd P instrs (i + 1) rest = (p.effG gd P x).apply (p.walkFrom gd P instrs i rest) := by
  simp [Prog.walkFrom, h]

theorem Prog.walkFrom_ge {gd : Guards} {p : Prog} {P : Place} {instrs : List Nat} (rest : List Out) :
    ∀ i, instrs.length ≤ i → p.walkFrom gd P instrs i rest = p.walkFrom gd P instrs instrs.length rest := by
  intro i
  induction i with
  | zero => intro h; have : instrs.length = 0 := by omega
            simp [this]
  | succ i ih =>
    intro h
    by_cases hle : instrs.length ≤ i
    · have hn : instrs[i]? = none := List.getElem?_eq_none hle
      simp only [Prog.walkFrom, hn]
      exact ih hle
    · have : instrs.length = i + 1 := by omega
      rw [this]

/-- An instruction that neither stores nor makes a variable does not change
what a walk finds. -/
theorem Prog.effG_skip {gd : Guards} {p : Prog} {P : Place} {x : Nat}
    (hs : ∀ a v, p.ops[x]? ≠ some (.store a v)) (hr : p.ops[x]? ≠ some (.root true)) :
    p.effG gd P x = .skip := by
  unfold Prog.effG
  cases h : p.ops[x]? with
  | none => rfl
  | some op =>
    cases op with
    | store a v => exact absurd h (hs a v)
    | root k => cases k with
      | true => exact absurd h hr
      | false => rfl
    | _ => rfl

theorem Prog.outAt_succ {gd : Guards} {p : Prog} {P : Place} {E : List (List Out)} {b i x : Nat}
    {blk : Block} (hb : p.blocks[b]? = some blk) (hx : blk.instrs[i]? = some x) :
    p.outAt gd P E b (i + 1) = (p.effG gd P x).apply (p.outAt gd P E b i) := by
  simp only [Prog.outAt, hb]
  exact Prog.walkFrom_succ _ hx

/-- What the walk from the end of a block finds is in the table. -/
theorem Prog.outAt_end {p : Prog} {P : Place} {E : List (List Out)} (hs : p.stable Guards.real P E = true)
    {b : Nat} {blk : Block} (hb : p.blocks[b]? = some blk) (i : Nat) (hi : blk.instrs.length ≤ i)
    {o : Out} (ho : o ∈ p.outAt Guards.real P E b i) : o ∈ E.getD b [] := by
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  simp only [Prog.outAt, hb] at ho
  rw [Prog.walkFrom_ge _ i hi] at ho
  unfold Prog.stable at hs
  have := (List.all_eq_true.1 hs) b (List.mem_range.2 hlt)
  have := (List.all_eq_true.1 this) o (by simpa [Prog.endOut, hb] using ho)
  simpa using this

theorem Prog.mem_topOf {p : Prog} {P : Place} {E : List (List Out)} {t b : Nat} {blk : Block}
    (hb : p.blocks[t]? = some blk) (hp : b ∈ blk.preds) {o : Out} (ho : o ∈ E.getD b []) :
    o ∈ p.topOf Guards.real P E t := by
  have hne : blk.preds.isEmpty = false := by
    cases h : blk.preds with
    | nil => simp [h] at hp
    | cons => rfl
  unfold Prog.topOf Prog.topOfW Prog.topMain
  simp only [hb, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have : ∀ (l : List Nat), b ∈ l →
      o ∈ l.foldr (fun q acc => Out.union (E.getD q []) acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons q l ih =>
      intro h
      simp only [List.foldr_cons, Out.mem_union]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ho
      · exact Or.inr (ih h)
  exact this _ hp

/-- At the entry of the function, which has no block before it, a walk finds the
value that the caller passed. -/
theorem Prog.topOf_entry {p : Prog} {P : Place} {E : List (List Out)} {blk : Block}
    (hb : p.blocks[0]? = some blk) (hp : blk.preds = []) (hc : blk.clo = false) :
    p.topOf Guards.real P E 0 = [.unknown] := by
  simp [Prog.topOf, Prog.topOfW, Prog.topMain, hb, hp, hc, Guards.real]

/-- In a block that is not in a closure, the top is what the blocks before it
lead to (`Prog.topMain`). -/
theorem Prog.topOf_main {p : Prog} {P : Place} {E : List (List Out)} {b : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (hc : blk.clo = false) :
    p.topOf Guards.real P E b = p.topMain Guards.real E b := by
  simp [Prog.topOf, Prog.topOfW, hb, hc]

/-- What the walk from a call of a closure finds, from the top of the block of
the call as the tracer takes it there (`Prog.topOf`), is found at the entry of
the closure. -/
theorem Prog.mem_topOf_site {p : Prog} {P : Place} {E : List (List Out)} {e : Nat} {blk : Block}
    (hb : p.blocks[e]? = some blk) (hc : blk.clo = true) (hp : blk.preds = []) {site : Nat × Nat}
    (hsite : site ∈ p.callSites e) {o : Out}
    (ho : o ∈ p.siteOutW Guards.real P (p.topOfW Guards.real P E (p.topMain Guards.real E)) site) :
    o ∈ p.topOf Guards.real P E e := by
  have hck : Guards.real.capturedKnown = true := rfl
  have hat : Guards.real.atCalls = true := rfl
  have hac : Guards.real.allCalls = true := rfl
  have hnr : Guards.real.nestedRuns = true := rfl
  unfold Prog.topOf Prog.topOfW
  simp only [hb, hc, hp, List.isEmpty_nil, Bool.and_self, ↓reduceIte, hck, hat, hac, hnr, Prog.runSites]
  refine Out.mem_union.2 (Or.inl ?_)
  have : ∀ (l : List (Nat × Nat)), site ∈ l →
      o ∈ l.foldr (fun (site : Nat × Nat) acc =>
        Out.union (p.siteOutW Guards.real P (p.topOfW Guards.real P E (p.topMain Guards.real E)) site) acc) [] := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons q l ih =>
      intro h
      simp only [List.foldr_cons, Out.mem_union]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ho
      · exact Or.inr (ih h)
  exact this _ hsite

/-- A walk that gets to the entry of a closure goes on from each place that
calls it: what a walk finds from there is found from the entry. -/
theorem Prog.topOf_call {p : Prog} {P : Place} {E : List (List Out)} {e x b i : Nat} {blk : Block}
    (hb : p.blocks[e]? = some blk) (hc : blk.clo = true) (hp : blk.preds = [])
    (hop : p.ops[x]? = some (.callFn e)) (hpt : p.pointOf x = some (b, i)) (hbc : p.cloOf b = false)
    {o : Out} (ho : o ∈ p.outAt Guards.real P E b i) : o ∈ p.topOf Guards.real P E e := by
  have hsite : (b, i) ∈ p.callSites e := by
    unfold Prog.callSites
    refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
    simp [hop, hpt]
  have hcb : ∃ cb, p.blocks[b]? = some cb ∧ cb.clo = false := by
    unfold Prog.cloOf at hbc
    cases hcb : p.blocks[b]? with
    | none => simp [Prog.outAt, hcb] at ho
    | some cb => simp only [hcb, Option.any_some] at hbc; exact ⟨cb, rfl, by simpa using hbc⟩
  obtain ⟨cb, hcb, hcbc⟩ := hcb
  have hout : o ∈ p.walkFrom Guards.real P cb.instrs i (p.topMain Guards.real E b) := by
    simpa [Prog.outAt, hcb, Prog.topOf_main hcb hcbc] using ho
  refine Prog.mem_topOf_site hb hc hp hsite ?_
  simpa [Prog.siteOutW, hcb, Prog.topOfW, hcbc] using hout

/-! ## What a run owes the walk -/

/-- What the walk finds for a variable that is read before anything is written
to it. -/
def Prog.zeroOf (p : Prog) (P : Place) : Out :=
  match p.ops[P.root]? with
  | some (.root true) => .zero P.root
  | _ => .unknown

/-- For every cell that a load may read, what the last store to it left is
among what the walk back from the point `(b, i)` finds; or nothing was written
there, and the zero value is. -/
def MemAt (p : Prog) (s : St) (b i : Nat) : Prop :=
  ∀ (P : Place) (E : List (List Out)) (l : Loc), P ∈ p.loadPlaces →
    p.table Guards.real P = some E → P.Denotes s.iv s.einst l →
    (∃ c, lastWrite s.mem l = some c ∧ Out.val c.src ∈ p.outAt Guards.real P E b i) ∨
    (lastWrite s.mem l = none ∧ p.zeroOf P ∈ p.outAt Guards.real P E b i)

structure MemInv (p : Prog) (s : St) : Prop where
  cell : MemAt p s s.blk s.idx

theorem MemAt.congr {p : Prog} {s t : St} {b i : Nat} (h : MemAt p s b i) (hm : t.mem = s.mem)
    (hi : t.einst = s.einst) (hv : t.iv = s.iv) : MemAt p t b i := by
  intro P E l hP hE hD
  rw [hm]
  rw [hv, hi] at hD
  exact h P E l hP hE hD

/-- Each cell, and each variable that is made, came from a value that the log
holds, and no cell is of an instance that is not made yet. -/
structure MemLog (p : Prog) (s : St) : Prop where
  cells : ∀ c ∈ s.mem, ∃ j : Nat, s.log[j]? = some (c.src, c.val)
  roots : ∀ r o, instOf s.inst r = some o → p.ops[r]? = some (.root true) →
    ∃ j : Nat, s.log[j]? = some (r, Val.nil)
  memFresh : ∀ c ∈ s.mem, c.loc.obj < s.fresh
  instFresh : ∀ ro ∈ s.inst, ro.2 < s.fresh

/-- The instances that the body of a closure that escaped reads: only in a body,
and each variable in them was made, with a nil event. -/
structure CapInv (p : Prog) (s : St) : Prop where
  fn : s.ret = none → s.cap = none
  roots : ∀ c, s.cap = some c → ∀ r o, instOf c r = some o → p.ops[r]? = some (.root true) →
    ∃ j : Nat, s.log[j]? = some (r, Val.nil)

theorem CapInv.keep {p : Prog} {s t : St} (h : CapInv p s) (hc : t.cap = s.cap) (hr : t.ret = s.ret)
    {new : Log Val} (hl : t.log = s.log ++ new) : CapInv p t := by
  refine ⟨fun h0 => by rw [hc]; exact h.fn (hr ▸ h0), fun c h1 r o h2 h3 => ?_⟩
  obtain ⟨j, hj⟩ := h.roots c (hc ▸ h1) r o h2 h3
  exact ⟨j, by rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj⟩

/-- What a run keeps, as it goes. A run is in the body of a closure exactly when
it has a place to come back to, and that is where it was in the function, with
memory as it is, since a body stores nothing. -/
structure RunInv (p : Prog) (s : St) : Prop where
  prov : Prov p.graph owner okAt s.log
  mem : MemInv p s
  log : MemLog p s
  clo : s.ret = none ↔ p.cloOf s.blk = false
  frame : ∀ f, s.ret = some f → p.cloOf f.blk = false ∧ MemAt p { s with cap := none } f.blk f.idx
  cap : CapInv p s

theorem RunInv.einst {p : Prog} {s : St} (h : RunInv p s) (hret : s.ret = none) : s.einst = s.inst := by
  simp [St.einst, h.cap.fn hret]

theorem instOf_mem {inst : List (Nat × Nat)} {r o : Nat} (h : instOf inst r = some o) :
    ∃ ro ∈ inst, ro.2 = o := by
  unfold instOf at h
  obtain ⟨ro, hro, hv⟩ := Option.map_eq_some_iff.1 h
  exact ⟨ro, List.mem_of_find?_eq_some hro, hv⟩

theorem instOf_cons_ne {inst : List (Nat × Nat)} {x o r : Nat} (h : r ≠ x) :
    instOf ((x, o) :: inst) r = instOf inst r := by
  simp [instOf, Ne.symm h]

theorem instOf_cons_self {inst : List (Nat × Nat)} {x o : Nat} : instOf ((x, o) :: inst) x = some o := by
  simp [instOf]

theorem instOf_paramInst {p : Prog} {r o : Nat} (h : instOf p.paramInst r = some o) :
    p.ops[r]? = some (.root false) := by
  unfold instOf at h
  obtain ⟨ro', hro', hv⟩ := Option.map_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some hro'
  have hfst : ro'.1 = r := by simpa using List.find?_some hro'
  unfold Prog.paramInst at hmem
  obtain ⟨r', _, hr'⟩ := List.mem_filterMap.1 hmem
  cases hop : p.ops[r']? with
  | none => simp [hop] at hr'
  | some op =>
    cases op <;> simp only [hop] at hr' <;> try (simp at hr'; done)
    rename_i k
    cases k with
    | true => simp at hr'
    | false =>
      simp only [Option.some.injEq] at hr'
      subst hr'
      rw [← hfst]
      exact hop

theorem Prog.mem_loadPlaces {p : Prog} {x a : Nat} {P : Place}
    (hx : p.ops[x]? = some (.load a)) (hP : p.place a = some P) : P ∈ p.loadPlaces := by
  unfold Prog.loadPlaces
  exact List.mem_filterMap.2 ⟨.load a, List.mem_of_getElem? hx, by simp [hP]⟩

theorem Prog.mem_storePlaces {p : Prog} {x a v : Nat} {S : Place}
    (hx : p.ops[x]? = some (.store a v)) (hS : p.place a = some S) : S ∈ p.storePlaces := by
  unfold Prog.storePlaces
  exact List.mem_filterMap.2 ⟨.store a v, List.mem_of_getElem? hx, by simp [hS]⟩

/-! ## What a well formed program says of its memory -/

theorem Prog.wf_entry {p : Prog} (h : p.wf = true) : ∃ blk, p.blocks[0]? = some blk ∧ blk.preds = [] := by
  have hc : p.wfCore = true := Prog.wf_core h
  have hne : 0 < p.blocks.length := by
    unfold Prog.wfCore at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1
  obtain ⟨blk, hb⟩ : ∃ blk, p.blocks[0]? = some blk :=
    ⟨p.blocks[0], List.getElem?_eq_getElem hne⟩
  refine ⟨blk, hb, ?_⟩
  have hm := Prog.wf_mem h
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have := hm.2
  simpa [hb] using this

theorem Prog.wf_succ {p : Prog} (h : p.wf = true) {b t : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (ht : t ∈ blk.succs) :
    ∃ bt, p.blocks[t]? = some bt ∧ b ∈ bt.preds := by
  have hm := Prog.wf_mem h
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have hlt : b < p.blocks.length := (List.getElem?_eq_some_iff.1 hb).1
  have h1 := (List.all_eq_true.1 hm.1.2) b (List.mem_range.2 hlt)
  simp only [hb, Option.all_some] at h1
  have h2 := (List.all_eq_true.1 h1) t ht
  cases hbt : p.blocks[t]? with
  | none => simp [hbt] at h2
  | some bt =>
    simp only [hbt, Option.any_some] at h2
    exact ⟨bt, rfl, by simpa using h2⟩

theorem Prog.wf_cover {p : Prog} (h : p.wf = true) {S P : Place}
    (hS : S ∈ p.storePlaces) (hP : P ∈ p.loadPlaces) :
    P.path.length ≤ S.path.length ∨ S.cover P = .none := by
  have hm := Prog.wf_mem h
  unfold Prog.wfMem at hm
  simp only [Bool.and_eq_true] at hm
  have := (List.all_eq_true.1 (List.all_eq_true.1 hm.1.1.2 S hS) P hP)
  simpa using this

/-! ## What a well formed program says of its closures -/

theorem Prog.wf_entry_main {p : Prog} (h : p.wf = true) {blk : Block} (hb : p.blocks[0]? = some blk) :
    blk.clo = false := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  simpa [hb] using h.2

theorem Prog.wf_succ_clo {p : Prog} (h : p.wf = true) {b t : Nat} {blk : Block}
    (hb : p.blocks[b]? = some blk) (ht : t ∈ blk.succs) : p.cloOf t = blk.clo := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.2) blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.1) t ht
  unfold Prog.cloOf
  cases hbt : p.blocks[t]? with
  | none => simp [hbt] at h2
  | some bt => simpa [hbt] using h2

/-- A store and a variable that is made are in the function, not in a closure. -/
theorem Prog.wf_instr_main {p : Prog} (h : p.wf = true) {blk : Block} {b i x : Nat}
    (hb : p.blocks[b]? = some blk) (hi : blk.instrs[i]? = some x)
    (hx : (∃ a v, p.ops[x]? = some (.store a v)) ∨ p.ops[x]? = some (.root true)) : p.cloOf b = false := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.2) blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.2) x (List.mem_of_getElem? hi)
  unfold Prog.cloOf
  simp only [hb, Option.any_some]
  rcases hx with ⟨a, v, hx⟩ | hx <;> simp only [hx] at h2 <;> simpa using h2

theorem Prog.wf_call {p : Prog} (h : p.wf = true) {x e : Nat} (hop : p.ops[x]? = some (.callFn e)) :
    ∃ blk, p.blocks[e]? = some blk ∧ blk.clo = true ∧ blk.preds = [] := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.1.1.1) _ (List.mem_of_getElem? hop)
  simp only at h1
  cases hbe : p.blocks[e]? with
  | none => simp [hbe] at h1
  | some blk =>
    simp only [hbe, Option.any_some, Bool.and_eq_true] at h1
    exact ⟨blk, rfl, h1.1, by simpa using h1.2⟩

theorem Prog.wf_defer {p : Prog} (h : p.wf = true) {x e : Nat} (hop : p.ops[x]? = some (.deferFn e)) :
    ∃ blk, p.blocks[e]? = some blk ∧ blk.clo = true ∧ blk.preds = [] := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.1.1.1) _ (List.mem_of_getElem? hop)
  simp only at h1
  cases hbe : p.blocks[e]? with
  | none => simp [hbe] at h1
  | some blk =>
    simp only [hbe, Option.any_some, Bool.and_eq_true] at h1
    exact ⟨blk, rfl, h1.1, by simpa using h1.2⟩

/-- A `defer` is in the function, or the closure it defers is nested. -/
theorem Prog.wf_deferFn_inner {p : Prog} (h : p.wf = true) {blk : Block} {b i x e : Nat}
    (hb : p.blocks[b]? = some blk) (hi : blk.instrs[i]? = some x)
    (hx : p.ops[x]? = some (.deferFn e)) : blk.clo = false ∨ p.innerOk e = true := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.2) blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.2) x (List.mem_of_getElem? hi)
  simp only [hx, Bool.or_eq_true, Bool.not_eq_true'] at h2
  exact h2

theorem Prog.wf_mkClosure_inner {p : Prog} (h : p.wf = true) {blk : Block} {b i x e : Nat}
    (hb : p.blocks[b]? = some blk) (hi : blk.instrs[i]? = some x)
    (hx : p.ops[x]? = some (.mkClosure e)) : blk.clo = false ∨ p.innerOk e = true := by
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.1 h.1.2) blk (List.mem_of_getElem? hb)
  simp only [Bool.and_eq_true] at h1
  have h2 := (List.all_eq_true.1 h1.2) x (List.mem_of_getElem? hi)
  simp only [hx, Bool.or_eq_true, Bool.not_eq_true'] at h2
  exact h2

/-- The blocks after a `defer` are closed under the blocks they lead to. -/
theorem Prog.wf_afterClosed {p : Prog} (h : p.wf = true) {x e : Nat} (hop : p.ops[x]? = some (.deferFn e))
    {b i : Nat} (hpt : p.pointOf x = some (b, i)) : p.afterClosed b = true := by
  obtain ⟨blk, hbe, -, -⟩ := Prog.wf_defer h hop
  have hsite : (b, i) ∈ p.deferSites e := by
    unfold Prog.deferSites
    refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
    simp [hop, hpt]
  have h := Prog.wf_clo h
  unfold Prog.wfClo at h
  simp only [Bool.and_eq_true] at h
  have hlt : e < p.blocks.length := (List.getElem?_eq_some_iff.1 hbe).1
  exact (List.all_eq_true.1 ((List.all_eq_true.1 h.1.1.2) e (List.mem_range.2 hlt))) _ hsite

theorem Place.cover_must_len {S P : Place} (h : S.cover P = .must) : S.path.length ≤ P.path.length := by
  unfold Place.cover Place.coverWith at h
  by_cases hc : S.root ≠ P.root ∨ P.path.length < S.path.length
  · simp [hc] at h
  · simp only [not_or, Decidable.not_not, Nat.not_lt] at hc
    exact hc.2

/-! ## The invariant is kept -/

theorem MemLog.of_ext {p : Prog} {s t : St} (h : MemLog p s) (hm : t.mem = s.mem)
    (hi : t.inst = s.inst) (hf : t.fresh = s.fresh) {new : Log Val} (hl : t.log = s.log ++ new) :
    MemLog p t := by
  have old : ∀ (j : Nat) (e : Nat × Val), s.log[j]? = some e → t.log[j]? = some e := by
    intro j e hj
    rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]
    exact hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hm] at hc
    obtain ⟨j, hj⟩ := h.cells c hc
    exact ⟨j, old j _ hj⟩
  · intro r o hr hop
    rw [hi] at hr
    obtain ⟨j, hj⟩ := h.roots r o hr hop
    exact ⟨j, old j _ hj⟩
  · intro c hc
    rw [hm] at hc; rw [hf]
    exact h.memFresh c hc
  · intro ro hro
    rw [hi] at hro; rw [hf]
    exact h.instFresh ro hro

theorem MemInv.congr {p : Prog} {s t : St} (h : MemInv p s) (hm : t.mem = s.mem)
    (hi : t.einst = s.einst) (hv : t.iv = s.iv)
    (ho : ∀ P E, p.outAt Guards.real P E t.blk t.idx = p.outAt Guards.real P E s.blk s.idx) :
    MemInv p t := by
  refine ⟨fun P E l hP hE hD => ?_⟩
  rw [hm, ho]
  rw [hv, hi] at hD
  exact h.cell P E l hP hE hD

/-- A step that leaves memory as it is, and where the run comes back to, keeps
the frame. -/
theorem RunInv.frame_keep {p : Prog} {s t : St} (h : RunInv p s) (hm : t.mem = s.mem)
    (hi : t.inst = s.inst) (hv : t.iv = s.iv) (hr : t.ret = s.ret) :
    ∀ f, t.ret = some f → p.cloOf f.blk = false ∧ MemAt p { t with cap := none } f.blk f.idx := by
  intro f hf
  rw [hr] at hf
  obtain ⟨h1, h2⟩ := h.frame f hf
  exact ⟨h1, h2.congr hm (by simp [St.einst, hi]) hv⟩

theorem Prog.effG_real_skip {p : Prog} {P : Place} {x : Nat} (hx : (p.ops[x]?).any Op.isMem = false) :
    p.effG Guards.real P x = .skip := by
  apply Prog.effG_skip
  · intro a v h; simp [h, Op.isMem] at hx
  · intro h; simp [h, Op.isMem] at hx

theorem Prog.effG_real_skip_load {p : Prog} {P : Place} {x a : Nat} (hx : p.ops[x]? = some (.load a)) :
    p.effG Guards.real P x = .skip := by
  apply Prog.effG_skip
  · intro a v h; rw [hx] at h; cases h
  · intro h; rw [hx] at h; cases h

theorem Prog.exec_ext {p : Prog} {x : Nat} {log log' : Log Val} (h : log' ∈ p.exec x log) :
    ∃ new, log' = log ++ new := by
  by_cases hl : ∃ param arg, p.ops[x]? = some (.litCall param arg)
  · obtain ⟨param, arg, hop⟩ := hl
    unfold Prog.exec at h
    simp only [hop] at h
    split at h
    · simp only [List.mem_singleton] at h
      exact ⟨_, h⟩
    · simp at h
  · have hnl : ∀ param arg, p.ops[x]? ≠ some (.litCall param arg) :=
      fun param arg hh => hl ⟨param, arg, hh⟩
    obtain ⟨new, h, _⟩ := exec_fits p x log log' hnl h
    exact ⟨new, h⟩

theorem RunInv.exec {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hm : (p.ops[x]?).any Op.isMem = false) {log' : Log Val} (hlog : log' ∈ p.exec x s.log) :
    RunInv p { s with idx := s.idx + 1, log := log' } := by
  obtain ⟨new, rfl⟩ := Prog.exec_ext hlog
  refine ⟨exec_prov hwf x h.prov hlog, ?_, h.log.of_ext rfl rfl rfl rfl, h.clo,
    h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl rfl⟩
  refine h.mem.congr rfl rfl rfl fun P E => ?_
  show p.outAt Guards.real P E s.blk (s.idx + 1) = _
  rw [Prog.outAt_succ hb hi, Prog.effG_real_skip hm]
  rfl

theorem RunInv.block {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b bt : Block} {t : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = none) (ht : t ∈ b.succs)
    (hbt : p.blocks[t]? = some bt) :
    RunInv p { s with blk := t, idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log } := by
  have hc : p.cloOf t = p.cloOf s.blk := by
    rw [Prog.wf_succ_clo hwf hb ht]
    unfold Prog.cloOf
    simp [hb]
  refine ⟨h.prov.append (phiEntries_fit p bt s.blk s.log), ?_, h.log.of_ext rfl rfl rfl rfl,
    by rw [hc]; exact h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl rfl⟩
  refine ⟨fun P E l hP hE hD => ?_⟩
  have hs : p.stable Guards.real P E = true := by
    unfold Prog.table at hE
    exact Prog.fixTable_stable _ _ _ hE
  obtain ⟨bt', hbt', hpred⟩ := Prog.wf_succ hwf hb ht
  rw [hbt] at hbt'
  cases hbt'
  have hlen : b.instrs.length ≤ s.idx := List.getElem?_eq_none_iff.1 hi
  have carry : ∀ o, o ∈ p.outAt Guards.real P E s.blk s.idx →
      o ∈ p.outAt Guards.real P E t 0 := by
    intro o ho
    have h1 := Prog.outAt_end hs hb s.idx hlen ho
    have h2 := Prog.mem_topOf (P := P) hbt hpred h1
    simpa [Prog.outAt, hbt, Prog.walkFrom] using h2
  rcases h.mem.cell P E l hP hE hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
  · exact Or.inl ⟨c, hc, carry _ ho⟩
  · exact Or.inr ⟨hn, carry _ ho⟩

theorem RunInv.init {p : Prog} (hwf : p.wf = true) (iv orc : List Nat) : RunInv p (p.initSt iv orc) := by
  obtain ⟨blk, hb, hp⟩ := Prog.wf_entry hwf
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun P E l hP hE hD => ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    ⟨fun _ => rfl, fun c hc => by simp [Prog.initSt] at hc⟩⟩
  · intro k; simp [Prog.initSt]
  · intro k; simp [Prog.initSt]
  · intro k; simp [Prog.initSt]
  · intro k; simp [Prog.initSt]
  · right
    refine ⟨by simp [Prog.initSt, lastWrite], ?_⟩
    have hroot : p.ops[P.root]? = some (.root false) := instOf_paramInst hD.2.1
    have : p.zeroOf P = .unknown := by simp [Prog.zeroOf, hroot]
    rw [this]
    simp only [Prog.initSt, Prog.outAt, hb, Prog.walkFrom]
    rw [Prog.topOf_entry hb hp (Prog.wf_entry_main hwf hb)]
    simp
  · intro c hc; simp [Prog.initSt] at hc
  · intro r o hr hop
    have : p.ops[r]? = some (.root false) := instOf_paramInst hr
    rw [this] at hop; cases hop
  · intro c hc; simp [Prog.initSt] at hc
  · intro ro hro
    simp only [Prog.initSt, Prog.paramInst] at hro ⊢
    obtain ⟨r, _, hr⟩ := List.mem_filterMap.1 hro
    cases hop : p.ops[r]? with
    | none => simp [hop] at hr
    | some op =>
      cases op <;> simp only [hop] at hr <;> try (simp at hr; done)
      rename_i k
      cases k <;> simp at hr
      subst hr; simp
  · simp only [Prog.initSt, true_iff]
    simp [Prog.cloOf, hb, Prog.wf_entry_main hwf hb]
  · intro f hf; simp [Prog.initSt] at hf

/-! ## The node of a variable that is made, and of a load -/

theorem nodeOf_root {p : Prog} {n : Nat} {k : Bool} (hop : p.ops[owner n]? = some (.root k)) :
    (∀ w, nodeOf p n = .leaf w → w = neutral ∨ w = no) ∧ (∀ cs, nodeOf p n ≠ .phi cs) ∧
    (∀ cs, nodeOf p n ≠ .alt cs) := by
  unfold nodeOf nodeOfG nodeOfT
  simp only [hop]
  refine ⟨fun w h => ?_, fun cs => ?_, fun cs => ?_⟩
  · split at h
    · simp only [Node.leaf.injEq] at h; exact Or.inl h.symm
    · simp only [Node.leaf.injEq] at h; exact Or.inr h.symm
  · split <;> simp
  · split <;> simp

theorem Prog.outsTable_get (gd : Guards) (p : Prog) {x : Nat} (hx : x < p.ops.length) :
    (p.outsTable gd)[x]? = some (p.outsAt gd x) := by
  simp [Prog.outsTable, hx]

theorem nodeOf_load {p : Prog} {n a : Nat} (hop : p.ops[owner n]? = some (.load a)) :
    (∀ w, nodeOf p n = .leaf w → w = no) ∧ (∀ cs, nodeOf p n ≠ .alt cs) ∧
    (∀ cs, nodeOf p n = .phi cs → ∃ outs, p.outsAt Guards.real (owner n) = some outs ∧
      Out.unknown ∉ outs ∧ cs = outs.map (p.outNode Guards.real (stateOf n))) := by
  have hx : owner n < p.ops.length := (List.getElem?_eq_some_iff.1 hop).1
  unfold nodeOf nodeOfG nodeOfT
  simp only [hop, Prog.outsTable_get Guards.real p hx, Option.bind_some, id]
  refine ⟨fun w h => ?_, fun cs h => ?_, fun cs h => ?_⟩
  · split at h
    · split at h
      · split at h
        · simp only [Node.leaf.injEq] at h; exact h.symm
        · simp [Guards.real] at h
      · simp only [Node.leaf.injEq] at h; exact h.symm
    · simp only [Node.leaf.injEq] at h; exact h.symm
  · split at h
    · split at h
      · split at h
        · simp at h
        · simp [Guards.real] at h
      · simp at h
    · simp at h
  · split at h
    · split at h
      · rename_i outs hout
        split at h
        · simp at h
        · rename_i hu
          simp only [Guards.real, ↓reduceIte, Node.phi.injEq] at h
          exact ⟨outs, hout, hu, h.symm⟩
      · simp at h
    · simp at h

theorem Prog.outsAt_spec {p : Prog} {x a : Nat} {outs : List Out}
    (hop : p.ops[x]? = some (.load a)) (h : p.outsAt Guards.real x = some outs) :
    ∃ P E b i, p.place a = some P ∧ p.table Guards.real P = some E ∧ p.pointOf x = some (b, i) ∧
      outs = p.outAt Guards.real P E b i := by
  unfold Prog.outsAt at h
  simp only [hop] at h
  split at h
  · rename_i P b i hP hpt
    obtain ⟨E, hE, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨P, E, b, i, hP, hE, hpt, h2.symm⟩
  · simp at h

/-- What a load of a cell that holds `v` owes the graph. -/
theorem load_fits {p : Prog} {s : St} (hI : RunInv p s) {x a : Nat} {l : Loc} {orc' : List Nat}
    (hop : p.ops[x]? = some (.load a)) (hpt : p.pointOf x = some (s.blk, s.idx))
    (hev : p.evalAddr s.iv s.einst p.ops.length a s.orc = some (l, orc')) {v : Val}
    (hv : (∃ c, lastWrite s.mem l = some c ∧ v = c.val) ∨
      (lastWrite s.mem l = none ∧ (p.ops[l.root]? = some (.root true) → v = .nil))) :
    p.Fits s.log (x, v) := by
  obtain ⟨P0, hP0, hD0⟩ := Prog.evalAddr_denotes p s.iv s.einst _ a s.orc l orc' hev
  have hpl : p.place a = some P0 := hP0
  have hLP : P0 ∈ p.loadPlaces := Prog.mem_loadPlaces hop hpl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hy
    rw [Prog.graph_node] at hy
    have := (nodeOf_load (p := p) (n := n) (by rw [hn]; exact hop)).1 yes hy
    cases this
  · intro n hn hy
    rw [Prog.graph_node] at hy
    have := (nodeOf_load (p := p) (n := n) (by rw [hn]; exact hop)).1 neutral hy
    cases this
  · intro n cs hn hy
    rw [Prog.graph_node] at hy
    obtain ⟨_, _, hphi⟩ := nodeOf_load (p := p) (n := n) (by rw [hn]; exact hop)
    obtain ⟨outs, hout, hunk, rfl⟩ := hphi cs hy
    rw [hn] at hout
    obtain ⟨P, E, b, i, hP, hE, hpt', rfl⟩ := Prog.outsAt_spec hop hout
    rw [hP] at hpl; cases hpl
    rw [hpt] at hpt'; cases hpt'
    rcases hI.mem.cell P0 E l hLP hE hD0 with ⟨c, hc, ho⟩ | ⟨hn0, ho⟩
    · have hvc : v = c.val := by
        rcases hv with ⟨c', hc', hv'⟩ | ⟨hn', _⟩
        · rw [hc] at hc'; cases hc'; exact hv'
        · rw [hc] at hn'; cases hn'
      obtain ⟨j, hj⟩ := hI.log.cells c (List.mem_of_find?_eq_some hc)
      refine ⟨_, List.mem_map.2 ⟨.val c.src, ho, rfl⟩, j, (List.getElem?_eq_some_iff.1 hj).1,
        c.val, ?_, ?_⟩
      · simpa [Prog.outNode, Prog.edgeNodeG, owner_nodeId] using hj
      · intro hok
        rw [hvc]
        simpa [okAt, Prog.outNode, Prog.edgeNodeG, stateOf_nodeId] using hok
    · by_cases hr : p.ops[P0.root]? = some (.root true)
      · have hz : p.zeroOf P0 = .zero P0.root := by simp [Prog.zeroOf, hr]
        rw [hz] at ho
        have hvn : v = .nil := by
          rcases hv with ⟨c', hc', _⟩ | ⟨_, hn'⟩
          · rw [hn0] at hc'; cases hc'
          · apply hn'
            rw [hD0.1]; exact hr
        obtain ⟨j, hj⟩ : ∃ j : Nat, s.log[j]? = some (P0.root, Val.nil) := by
          cases hc : s.cap with
          | none => exact hI.log.roots P0.root l.obj (by simpa [St.einst, hc] using hD0.2.1) hr
          | some c => exact hI.cap.roots c hc P0.root l.obj (by simpa [St.einst, hc] using hD0.2.1) hr
        refine ⟨_, List.mem_map.2 ⟨.zero P0.root, ho, rfl⟩, j, (List.getElem?_eq_some_iff.1 hj).1,
          .nil, ?_, ?_⟩
        · simpa [Prog.outNode, owner_nodeId] using hj
        · intro _
          rw [hvn]
          simp [okAt, Val.ok]
      · have hz : p.zeroOf P0 = .unknown := by
          unfold Prog.zeroOf
          split
          · rename_i h; exact absurd h hr
          · rfl
        rw [hz] at ho
        exact absurd ho hunk
  · intro n cs hn hy
    rw [Prog.graph_node] at hy
    exact absurd hy ((nodeOf_load (p := p) (n := n) (by rw [hn]; exact hop)).2.1 cs)

/-! ## The instructions of memory keep the invariant -/

theorem Prog.effG_real_root_self {p : Prog} {P : Place} {x : Nat} (hop : p.ops[x]? = some (.root true))
    (hr : P.root = x) : p.effG Guards.real P x = .stop (.zero x) := by
  simp [Prog.effG, hop, Guards.real, hr]

theorem Prog.effG_real_root_ne {p : Prog} {P : Place} {x : Nat} (hop : p.ops[x]? = some (.root true))
    (hr : P.root ≠ x) : p.effG Guards.real P x = .skip := by
  have : ¬ (x = P.root) := fun h => hr h.symm
  simp [Prog.effG, hop, Guards.real, this]

theorem lastWrite_obj {mem : List MemCell} {l : Loc} {c : MemCell} (h : lastWrite mem l = some c) :
    c ∈ mem ∧ c.loc = l := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- A variable that is made, which a run does again each time it passes. -/
theorem RunInv.root {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b : Block} {x : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.root true)) :
    RunInv p { s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst, fresh := s.fresh + 1, idx := s.idx + 1 } := by
  have hret : s.ret = none :=
    h.clo.2 (Prog.wf_instr_main hwf hb hi (Or.inr hop))
  have hcap : s.cap = none := h.cap.fn hret
  refine ⟨?_, ?_, ?_, h.clo, fun f hf => by simp [hret] at hf, ⟨fun _ => hcap, fun c hc => by simp [hcap] at hc⟩⟩
  · refine h.prov.append ?_
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn hy
      rw [Prog.graph_node] at hy
      rcases (nodeOf_root (p := p) (n := n) (by rw [hn]; exact hop)).1 yes hy with h | h <;> cases h
    · intro n _ _
      simp [okAt, Val.ok]
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      exact absurd hy ((nodeOf_root (p := p) (n := n) (by rw [hn]; exact hop)).2.1 cs)
    · intro n cs hn hy
      rw [Prog.graph_node] at hy
      exact absurd hy ((nodeOf_root (p := p) (n := n) (by rw [hn]; exact hop)).2.2 cs)
  · refine ⟨fun P E l hP hE hD => ?_⟩
    have hout : p.outAt Guards.real P E s.blk (s.idx + 1) =
        (p.effG Guards.real P x).apply (p.outAt Guards.real P E s.blk s.idx) :=
      Prog.outAt_succ hb hi
    show _ ∨ _
    replace hD : P.Denotes s.iv ((x, s.fresh) :: s.inst) l := by simpa [St.einst, hcap] using hD
    by_cases hr : P.root = x
    · obtain ⟨hlr, hio, hm⟩ := hD
      have hio' : instOf ((x, s.fresh) :: s.inst) P.root = some s.fresh := by rw [hr]; exact instOf_cons_self
      have hobj : l.obj = s.fresh := by
        have : some s.fresh = some l.obj := hio'.symm.trans hio
        exact (Option.some.inj this).symm
      have hnone : lastWrite s.mem l = none := by
        cases hlw : lastWrite s.mem l with
        | none => rfl
        | some c =>
          obtain ⟨hc, hcl⟩ := lastWrite_obj hlw
          have := h.log.memFresh c hc
          rw [hcl, hobj] at this
          omega
      refine Or.inr ⟨hnone, ?_⟩
      have hz : p.zeroOf P = .zero P.root := by simp [Prog.zeroOf, hr, hop]
      rw [hout, Prog.effG_real_root_self hop hr, hz, hr]
      simp [Eff.apply]
    · have hio : instOf ((x, s.fresh) :: s.inst) P.root = instOf s.inst P.root := instOf_cons_ne hr
      have hD' : P.Denotes s.iv s.einst l := by
        rw [h.einst hret]; exact ⟨hD.1, hio ▸ hD.2.1, hD.2.2⟩
      rw [hout, Prog.effG_real_root_ne hop hr]
      exact h.mem.cell P E l hP hE hD'
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨j, hj⟩ := h.log.cells c hc
      exact ⟨j, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj⟩
    · intro r o hr hop'
      by_cases hrx : r = x
      · subst hrx
        have : o = s.fresh := by
          have := hr
          rw [instOf_cons_self] at this
          exact (Option.some.inj this).symm
        exact ⟨s.log.length, by simp⟩
      · rw [instOf_cons_ne hrx] at hr
        obtain ⟨j, hj⟩ := h.log.roots r o hr hop'
        exact ⟨j, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj⟩
    · intro c hc
      have := h.log.memFresh c hc
      show c.loc.obj < s.fresh + 1
      omega
    · intro ro hro
      rcases List.mem_cons.1 hro with rfl | hro
      · show s.fresh < s.fresh + 1
        omega
      · have := h.log.instFresh ro hro
        show ro.2 < s.fresh + 1
        omega

theorem RunInv.store {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b : Block} {x a v : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.store a v)) {l : Loc} {orc' : List Nat} {w : Val}
    (hev : p.evalAddr s.iv s.inst p.ops.length a s.orc = some (l, orc')) (hw : lookup s.log v = some w) :
    RunInv p { s with mem := ⟨l, w, v⟩ :: s.mem, orc := orc', idx := s.idx + 1 } := by
  obtain ⟨S, hS, hSD⟩ := Prog.evalAddr_denotes p s.iv s.inst _ a s.orc l orc' hev
  have hpl : p.place a = some S := hS
  have hSP : S ∈ p.storePlaces := Prog.mem_storePlaces hop hpl
  have hret : s.ret = none :=
    h.clo.2 (Prog.wf_instr_main hwf hb hi (Or.inl ⟨a, v, hop⟩))
  have hcap : s.cap = none := h.cap.fn hret
  refine ⟨h.prov, ?_, ?_, h.clo, fun f hf => by simp [hret] at hf, ⟨fun _ => hcap, fun c hc => by simp [hcap] at hc⟩⟩
  · refine ⟨fun P E l' hP hE hD => ?_⟩
    have hout : p.outAt Guards.real P E s.blk (s.idx + 1) =
        (p.effG Guards.real P x).apply (p.outAt Guards.real P E s.blk s.idx) :=
      Prog.outAt_succ hb hi
    have heff : p.effG Guards.real P x = match Place.cover S P with
        | .none => .skip | .may => .may v | .must => .must v := by
      unfold Prog.effG
      rw [hop]
      simp only [hpl]
      rfl
    have hD' : P.Denotes s.iv s.inst l' := by simpa [St.einst, hcap] using hD
    have hcell : ∀ l', P.Denotes s.iv s.inst l' → _ := fun l' hD'' => h.mem.cell P E l' hP hE (by
      rw [h.einst hret]; exact hD'')
    show _ ∨ _
    rw [hout, heff]
    by_cases hll : l' = l
    · subst hll
      have hne := Place.cover_ne_none hSD hD'
      have hlw : lastWrite (⟨l', w, v⟩ :: s.mem) l' = some ⟨l', w, v⟩ := by
        simp [lastWrite]
      refine Or.inl ⟨⟨l', w, v⟩, hlw, ?_⟩
      cases hc : Place.cover S P with
      | none => exact absurd hc hne
      | may => simp [Eff.apply, Out.mem_union]
      | must => simp [Eff.apply]
    · have hlw : lastWrite (⟨l, w, v⟩ :: s.mem) l' = lastWrite s.mem l' := by
        simp [lastWrite, Ne.symm hll]
      rw [hlw]
      have hold := hcell l' hD'
      cases hc : Place.cover S P with
      | none => exact hold
      | may =>
        rcases hold with ⟨c, hc', ho⟩ | ⟨hn, ho⟩
        · exact Or.inl ⟨c, hc', by simp [Eff.apply, Out.mem_union, ho]⟩
        · exact Or.inr ⟨hn, by simp [Eff.apply, Out.mem_union, ho]⟩
      | must =>
        exfalso
        have hle : S.path.length ≤ P.path.length := Place.cover_must_len hc
        rcases Prog.wf_cover hwf hSP hP with hl | hn
        · exact hll (Place.cover_must_eq (Nat.le_antisymm hle hl) hc hSD hD').symm
        · rw [hc] at hn; cases hn
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨j, hj⟩ := lookup_spec hw
        exact ⟨j, hj⟩
      · exact h.log.cells c hc
    · intro r o hr hop'
      exact h.log.roots r o hr hop'
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨ro, hro, hv⟩ := instOf_mem hSD.2.1
        have := h.log.instFresh ro hro
        show l.obj < s.fresh
        omega
      · exact h.log.memFresh c hc
    · exact h.log.instFresh

theorem RunInv.load {p : Prog} {s : St} (h : RunInv p s) {b : Block} {x a : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.load a)) (hpt : p.pointOf x = some (s.blk, s.idx))
    {l : Loc} {orc' : List Nat} (hev : p.evalAddr s.iv s.einst p.ops.length a s.orc = some (l, orc'))
    {v : Val}
    (hv : (∃ c, lastWrite s.mem l = some c ∧ v = c.val) ∨
      (lastWrite s.mem l = none ∧ (p.ops[l.root]? = some (.root true) → v = .nil))) :
    RunInv p { s with log := s.log ++ [(x, v)], orc := orc', idx := s.idx + 1 } := by
  refine ⟨?_, ?_, ?_, h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl rfl⟩
  · refine h.prov.append ?_
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact load_fits h hop hpt hev hv
  · refine h.mem.congr rfl rfl rfl fun P E => ?_
    show p.outAt Guards.real P E s.blk (s.idx + 1) = _
    rw [Prog.outAt_succ hb hi, Prog.effG_real_skip_load hop]
    rfl
  · exact h.log.of_ext rfl rfl rfl rfl

/-! ## A closure is called, and returns -/

/-- A call of a closure. The run goes to its body, and what the walk finds from
the call is among what it finds from the entry of the body, which is where the
tracer takes a read of a captured variable to (`Prog.topOf_call`). It comes back
to the instruction after the call, with memory as it is now. -/
theorem RunInv.call {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) {b : Block} {x e : Nat}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = some x)
    (hop : p.ops[x]? = some (.callFn e)) (hpt : p.pointOf x = some (s.blk, s.idx))
    (hret : s.ret = none) :
    RunInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx + 1, s.prev⟩,
                      esc := (p.escMadeIn e).map (fun y => (y, s.inst)) ++ s.esc } := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_call hwf hop
  have hnc : p.cloOf s.blk = false := h.clo.1 hret
  have hcap : s.cap = none := h.cap.fn hret
  refine ⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_, ?_,
    ⟨fun hh => by simp at hh, fun c hc => by simp [hcap] at hc⟩⟩
  · intro P E l hP hE hD
    have carry : ∀ o, o ∈ p.outAt Guards.real P E s.blk s.idx → o ∈ p.outAt Guards.real P E e 0 := by
      intro o ho
      have := Prog.topOf_call hbe hcl hpr hop hpt hnc ho
      simpa [Prog.outAt, hbe, Prog.walkFrom] using this
    rcases h.mem.cell P E l hP hE hD with ⟨c, hc, ho⟩ | ⟨hn, ho⟩
    · exact Or.inl ⟨c, hc, carry _ ho⟩
    · exact Or.inr ⟨hn, carry _ ho⟩
  · simp [Prog.cloOf, hbe, hcl]
  · intro f hf
    simp only [Option.some.injEq] at hf
    subst hf
    refine ⟨hnc, ?_⟩
    intro P E l hP hE hD
    have hout : p.outAt Guards.real P E s.blk (s.idx + 1) =
        (p.effG Guards.real P x).apply (p.outAt Guards.real P E s.blk s.idx) :=
      Prog.outAt_succ hb hi
    have hskip : p.effG Guards.real P x = .skip := by
      apply Prog.effG_skip
      · intro a v hh; rw [hop] at hh; cases hh
      · intro hh; rw [hop] at hh; cases hh
    rw [hout, hskip]
    exact h.mem.cell P E l hP hE (by simpa [St.einst, hcap] using hD)

/-- The body of a closure returns, to where the run was. -/
theorem RunInv.ret {p : Prog} {s : St} (h : RunInv p s) {f : Frame} (hf : s.ret = some f) :
    RunInv p { s with blk := f.blk, idx := f.idx, prev := f.prev, ret := none, cap := none } := by
  obtain ⟨hc, hm⟩ := h.frame f hf
  refine ⟨h.prov, ⟨hm.congr rfl rfl rfl⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_,
    fun g hg => by simp at hg, ⟨fun _ => rfl, fun c hc => by simp at hc⟩⟩
  simp [hc]

end ZerologLintCtx
