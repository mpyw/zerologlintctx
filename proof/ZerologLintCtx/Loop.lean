import ZerologLintCtx.Escape

/-!
# A deferred closure reads the variables it captured

A `defer` takes the closure that its `mkClosure` made last, and the body runs at
the return on the instances that closure captured (`Prog.step`, `St.defers`).
A variable declared in a loop is a new one on each run of the loop, so a closure
deferred on an earlier run reads its own variable, not the latest. The tracer
reads such a variable as it reads one in a closure that escapes: what reaches
where the closure is made, and the stores after that before the variable is
made again (`Prog.deferredOut`, `walkToRuns`, `store.go:1891`). `EscInv` keeps
that walk for the instances that each closure made captured.

For a variable that is not declared in a loop, the tracer walks back from the
returns (`DeferInv`), which is about the latest instance. `LoopInv` is why
that is the captured one: a run makes such a variable once at most, since once
it has made it, the run is after the declaration (`Prog.afterPt`), and the
declaration is not after itself (`Prog.inLoop`).
-/

namespace ZerologLintCtx

open Verdict

/-! ## After the declaration of a variable -/

theorem Prog.afterPt_next {p : Prog} {m : Nat × Nat} {b i : Nat} (h : p.afterPt m b i = true) :
    p.afterPt m b (i + 1) = true := by
  unfold Prog.afterPt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr h

theorem Prog.afterPt_made {p : Prog} {b i : Nat} : p.afterPt (b, i) b (i + 1) = true := by
  simp [Prog.afterPt]

/-- A step from the end of a block to a block it leads to stays after the
point `m`, when the blocks that follow the block of `m` are closed. -/
theorem Prog.afterPt_succ {p : Prog} {m : Nat × Nat} {b i k : Nat} {blk : Block}
    (hc : p.followClosed m.1 = true) (h : p.afterPt m b i = true) (hb : p.blocks[b]? = some blk)
    (hk : k ∈ blk.succs) : p.afterPt m k 0 = true := by
  unfold Prog.followClosed at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  unfold Prog.afterPt at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at h ⊢
  refine Or.inr ?_
  rcases h with ⟨rfl, -⟩ | h
  · exact hc.1 k (by simp [hb, hk])
  · exact hc.2 b h k (by simp [hb, hk])

theorem Prog.wf_followClosed {p : Prog} (h : p.wf = true) {r : Nat} (hop : p.ops[r]? = some (.root true))
    {m : Nat × Nat} (hpt : p.pointOf r = some m) : p.followClosed m.1 = true := by
  have h := Prog.wf_loop h
  unfold Prog.wfLoop at h
  have := (List.all_eq_true.1 h) r (List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1)
  simpa [hop, hpt] using this

/-! ## What a run keeps of the variables a closure captured -/

/-- For each variable that is not declared in a loop, the instance in `snap` is
the latest one. -/
def CapLatest (p : Prog) (s : St) (snap : List (Nat × Nat)) : Prop :=
  ∀ r o, p.inLoop r = false → instOf snap r = some o → instOf s.inst r = some o

/-- A variable that is not declared in a loop and that the run made is behind
where the run is in the function. Each closure made captured the latest
instance of each such variable, and each `defer` that ran keeps what the
closure it defers captured, which is one of those. -/
structure LoopInv (p : Prog) (s : St) : Prop where
  made : ∀ r, p.ops[r]? = some (.root true) → p.inLoop r = false → (instOf s.inst r).isSome = true →
    ∃ m, p.pointOf r = some m ∧ p.afterPt m s.fpt.1 s.fpt.2 = true
  esc : ∀ c ∈ s.esc, CapLatest p s c.2
  defers : ∀ d ∈ s.defers, ∃ c ∈ s.esc, c.2 = d.2 ∧
    ∃ e, p.ops[c.1]? = some (.mkClosure e) ∧ p.ops[d.1]? = some (.deferFn e)

theorem LoopInv.init (p : Prog) (iv orc : List Nat) : LoopInv p (p.initSt iv orc) := by
  refine ⟨fun r hop _ hs => ?_, fun c hc => by simp [Prog.initSt] at hc, fun d hd => by simp [Prog.initSt] at hd⟩
  cases hio : instOf (p.initSt iv orc).inst r with
  | none => simp [hio] at hs
  | some o =>
    have := instOf_paramInst (p := p) (by simpa [Prog.initSt] using hio)
    rw [hop] at this
    cases this

/-- A step that leaves the instances, and where the run is in the function, as
they are, and drops none of the closures made. -/
theorem LoopInv.sub {p : Prog} {s t : St} (h : LoopInv p s) (hi : t.inst = s.inst) (hf : t.fpt = s.fpt)
    (he : t.esc = s.esc) (hd : ∀ d ∈ t.defers, d ∈ s.defers) : LoopInv p t := by
  refine ⟨fun r hop hl hs => ?_, fun c hc => ?_, fun d hdm => ?_⟩
  · rw [hi] at hs
    rw [hf]
    exact h.made r hop hl hs
  · rw [he] at hc
    intro r o hl hsn
    rw [hi]
    exact h.esc c hc r o hl hsn
  · rw [he]
    exact h.defers d (hd d hdm)

/-- An instruction that leaves the instances as they are. In the function, the
run moves on by one; in a body, it stays where it is in the function. -/
theorem LoopInv.instr {p : Prog} {s t : St} (h : LoopInv p s) (hi : t.inst = s.inst) (he : t.esc = s.esc)
    (hd : t.defers = s.defers) (hmain : s.ret = none → t.fpt = (s.blk, s.idx + 1))
    (hbody : ∀ f, s.ret = some f → t.fpt = s.fpt) : LoopInv p t := by
  cases hret : s.ret with
  | some f => exact h.sub hi (hbody f hret) he (fun d hdm => hd ▸ hdm)
  | none =>
    refine ⟨fun r hop hl hs => ?_, fun c hc r o hl hsn => ?_, fun d hdm => ?_⟩
    rotate_left
    · rw [he] at hc
      rw [hi]
      exact h.esc c hc r o hl hsn
    · rw [he]
      exact h.defers d (hd ▸ hdm)
    rw [hi] at hs
    obtain ⟨m, hpt, ha⟩ := h.made r hop hl hs
    have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
    rw [hfs] at ha
    rw [hmain hret]
    exact ⟨m, hpt, Prog.afterPt_next ha⟩

/-- A `mkClosure`: the closure captures the latest instances. -/
theorem LoopInv.closure {p : Prog} {s : St} (h : LoopInv p s) (x : Nat) (hret : s.ret = none) :
    LoopInv p { s with idx := s.idx + 1, esc := (x, s.inst) :: s.esc } := by
  have h' := h.instr (t := { s with idx := s.idx + 1 }) rfl rfl rfl (fun _ => by simp [St.fpt, hret])
    (fun f hf => by rw [hret] at hf; cases hf)
  refine ⟨h'.made, fun c hc => ?_, fun d hdm => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · intro r o _ hsn
      exact hsn
    · exact h.esc c hc
  · obtain ⟨c, hc, hcd, hce⟩ := h.defers d hdm
    exact ⟨c, List.mem_cons_of_mem _ hc, hcd, hce⟩

/-- A call of a closure from the function: the closures that escape that its body
makes count as made, and capture the latest instances. -/
theorem LoopInv.call {p : Prog} {s t : St} (h : LoopInv p s) (hret : s.ret = none) (hi : t.inst = s.inst)
    (hf : t.fpt = (s.blk, s.idx + 1)) {new : List (Nat × List (Nat × Nat))} (he : t.esc = new ++ s.esc)
    (hnew : ∀ c ∈ new, c.2 = s.inst) (hd : t.defers = s.defers) : LoopInv p t := by
  have h' := h.instr (t := { t with esc := s.esc }) hi rfl hd (fun _ => hf)
    (fun f hf' => by rw [hret] at hf'; cases hf')
  refine ⟨h'.made, fun c hc => ?_, fun d hdm => ?_⟩
  · rw [he] at hc
    rcases List.mem_append.1 hc with hc | hc
    · intro r o _ hsn
      rw [hi, ← hnew c hc]
      exact hsn
    · intro r o hl hsn
      rw [hi]
      exact h.esc c hc r o hl hsn
  · rw [hd] at hdm
    obtain ⟨c, hc, hcd, hce⟩ := h.defers d hdm
    exact ⟨c, by rw [he]; exact List.mem_append_right _ hc, hcd, hce⟩

/-- A `defer`: it keeps what the latest closure made of its body captured. -/
theorem LoopInv.defer {p : Prog} {s : St} (h : LoopInv p s) {x e : Nat} (hop : p.ops[x]? = some (.deferFn e))
    {c : Nat × List (Nat × Nat)} (hc : s.esc.find? (fun c => decide (p.ops[c.1]? = some (.mkClosure e))) = some c)
    (hret : s.ret = none) :
    LoopInv p { s with idx := s.idx + 1, defers := (x, c.2) :: s.defers } := by
  have h' := h.instr (t := { s with idx := s.idx + 1 }) rfl rfl rfl (fun _ => by simp [St.fpt, hret])
    (fun f hf => by rw [hret] at hf; cases hf)
  refine ⟨h'.made, h.esc, fun d hdm => ?_⟩
  rcases List.mem_cons.1 hdm with rfl | hdm
  · have hmk : p.ops[c.1]? = some (.mkClosure e) := by simpa using List.find?_some hc
    exact ⟨c, List.mem_of_find?_eq_some hc, rfl, e, hmk, hop⟩
  · exact h.defers d hdm

/-- A variable made at the point the graph has it. Not declared in a loop, it
was not made before, so each closure made before has none of it. -/
theorem LoopInv.root {p : Prog} {s : St} (h : LoopInv p s) {x : Nat} (hop : p.ops[x]? = some (.root true))
    (hpt : p.pointOf x = some (s.blk, s.idx)) (hret : s.ret = none) :
    LoopInv p { s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst,
                       fresh := s.fresh + 1, idx := s.idx + 1 } := by
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hft : ({ s with log := s.log ++ [(x, .nil)], inst := (x, s.fresh) :: s.inst,
                       fresh := s.fresh + 1, idx := s.idx + 1 } : St).fpt = (s.blk, s.idx + 1) := by
    simp [St.fpt, hret]
  -- Not declared in a loop, `x` was not made before.
  have hnew : p.inLoop x = false → instOf s.inst x = none := by
    intro hl
    cases hio : instOf s.inst x with
    | none => rfl
    | some o =>
      obtain ⟨m, hm, ha⟩ := h.made x hop hl (by simp [hio])
      rw [hpt] at hm
      cases hm
      rw [hfs] at ha
      have : p.inLoop x = true := by simp [Prog.inLoop, hpt, ha]
      rw [hl] at this
      cases this
  refine ⟨fun r hop' hl hs => ?_, fun c hc r o hl hsn => ?_, h.defers⟩
  · rw [hft]
    by_cases hr : r = x
    · subst hr
      exact ⟨(s.blk, s.idx), hpt, Prog.afterPt_made⟩
    · simp only [instOf_cons_ne hr] at hs
      obtain ⟨m, hm, ha⟩ := h.made r hop' hl hs
      rw [hfs] at ha
      exact ⟨m, hm, Prog.afterPt_next ha⟩
  · by_cases hr : r = x
    · subst hr
      have := h.esc c hc r o hl hsn
      rw [hnew hl] at this
      cases this
    · show instOf ((x, s.fresh) :: s.inst) r = some o
      rw [instOf_cons_ne hr]
      exact h.esc c hc r o hl hsn

/-- A step from the end of a block of the function to a block it leads to. -/
theorem LoopInv.block {p : Prog} {s t : St} (hwf : p.wf = true) (h : LoopInv p s) {b : Block} {k : Nat}
    (hb : p.blocks[s.blk]? = some b) (hk : k ∈ b.succs) (hi : t.inst = s.inst) (he : t.esc = s.esc)
    (hd : t.defers = s.defers) (hret : s.ret = none) (hf : t.fpt = (k, 0)) : LoopInv p t := by
  refine ⟨fun r hop hl hs => ?_, fun c hc r o hl hsn => ?_, fun d hdm => ?_⟩
  rotate_left
  · rw [he] at hc
    rw [hi]
    exact h.esc c hc r o hl hsn
  · rw [he]
    exact h.defers d (hd ▸ hdm)
  rw [hi] at hs
  obtain ⟨m, hpt, ha⟩ := h.made r hop hl hs
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  rw [hfs] at ha
  rw [hf]
  exact ⟨m, hpt, Prog.afterPt_succ (Prog.wf_followClosed hwf hop hpt) ha hb hk⟩

/-- The body of a closure that escaped runs from a point of the function, and
comes back to it. -/
theorem LoopInv.escRun {p : Prog} {s t : St} (h : LoopInv p s) (ht : t ∈ p.escRuns s) : LoopInv p t := by
  unfold Prog.escRuns at ht
  split at ht
  · rename_i hret
    obtain ⟨c, _, ht⟩ := List.mem_filterMap.1 ht
    split at ht
    · split at ht
      · simp only [Option.some.injEq] at ht
        subst ht
        exact h.sub rfl (by simp [St.fpt, hret]) rfl (fun d hd => hd)
      · simp at ht
    · simp at ht
  · simp at ht

/-! ## The body of a deferred closure runs at the return -/

theorem Prog.mem_deferSites {p : Prog} {x e bd id : Nat} (hop : p.ops[x]? = some (.deferFn e))
    (hpt : p.pointOf x = some (bd, id)) : (bd, id) ∈ p.deferSites e := by
  unfold Prog.deferSites
  refine List.mem_filterMap.2 ⟨x, List.mem_range.2 (List.getElem?_eq_some_iff.1 hop).1, ?_⟩
  simp [hop, hpt]

/-- For a variable declared in a loop, what the walk for a closure that escapes
finds from where a deferred closure is made is among what the tracer takes at
the entry of its body. -/
theorem Prog.mem_deferredOut_loop {p : Prog} {P : Place} {E : List (List Out)} {top : Nat → List Out}
    {xd e bm im bd id : Nat} (hm : (bm, im) ∈ p.makeSites e)
    (hop : p.ops[xd]? = some (.deferFn e)) (hpt : p.pointOf xd = some (bd, id)) (hbc : p.cloOf bd = false)
    (hl : p.inLoop P.root = true)
    {o : Out} (ho : o ∈ p.escSite Guards.real P E (bm, im)) : o ∈ p.deferredOut Guards.real P E top e := by
  have hne : (p.deferSites e).any (fun site => !p.cloOf site.1) = true :=
    List.any_eq_true.2 ⟨(bd, id), Prog.mem_deferSites hop hpt, by simp [hbc]⟩
  unfold Prog.deferredOut
  have hld : Guards.real.loopDefer = true := rfl
  simp only [hld, hl, hne, Bool.and_self, ↓reduceIte]
  exact mem_foldr_union hm ho

theorem Prog.innerOk_deferSites {p : Prog} {e : Nat} (h : p.innerOk e = true) {site : Nat × Nat}
    (hs : site ∈ p.deferSites e) : p.cloOf site.1 = true := by
  unfold Prog.innerOk at h
  simp only [Bool.and_eq_true] at h
  exact (List.all_eq_true.1 h.1.1.2) site hs

/-- A closure made in a body is nested (`Prog.innerOk`). -/
theorem Prog.makeSites_inner {p : Prog} (hwf : p.wf = true) {e : Nat} {m : Nat × Nat}
    (hm : m ∈ p.makeSites e) (hc : p.cloOf m.1 = true) : p.innerOk e = true := by
  unfold Prog.makeSites at hm
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hm
  cases hopy : p.ops[y]? with
  | none => simp [hopy] at hy
  | some op =>
    cases op with
    | mkClosure e' =>
      simp only [hopy] at hy
      split at hy
      · rename_i he'
        subst e'
        obtain ⟨blk, hb, hx⟩ := Prog.pointOf_instr hy
        rcases Prog.wf_mkClosure_inner hwf hb hx hopy with h1 | h1
        · simp [Prog.cloOf, hb, h1] at hc
        · exact h1
      · simp at hy
    | _ => simp [hopy] at hy

/-- The walk for a closure that is deferred in the function starts where it is
made, which is in the function: a closure made in a body is never deferred in
the function. -/
theorem Prog.escFrom_deferred {p : Prog} (hwf : p.wf = true) {e bm im xd bd id : Nat}
    (hf : p.escFrom e (bm, im)) (hop : p.ops[xd]? = some (.deferFn e)) (hpt : p.pointOf xd = some (bd, id))
    (hbc : p.cloOf bd = false) : (bm, im) ∈ p.makeSites e := by
  rcases hf with ⟨hm, -⟩ | ⟨g, m, -, hm, hmc, -, -⟩
  · exact hm
  · have := Prog.innerOk_deferSites (Prog.makeSites_inner hwf hm hmc) (Prog.mem_deferSites hop hpt)
    rw [hbc] at this
    cases this

/-- At a return, the body of the latest closure deferred runs, on the instances
that the closure captured. For a variable declared in a loop, what the walk
for a closure that escapes finds from where it was made is among what the walk
finds at the entry of the body (`EscInv`). For any other, the captured
instance is the latest (`LoopInv`), and what the walk along the paths through
its `defer` finds from the return is (`DeferInv`). The body comes back to the
return, with memory as it is now. -/
theorem RunInv.pop {p : Prog} {s : St} (hwf : p.wf = true) (h : RunInv p s) (hd : DeferInv p s)
    (he : EscInv p s) (hl : LoopInv p s) {b : Block} {d : Nat × List (Nat × Nat)} {e : Nat}
    {rest : List (Nat × List (Nat × Nat))}
    (hb : p.blocks[s.blk]? = some b) (hi : b.instrs[s.idx]? = none) (hs : b.succs = [])
    (hret : s.ret = none) (hdf : s.defers = d :: rest) (hop : p.ops[d.1]? = some (.deferFn e)) :
    RunInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩,
                      defers := rest, cap := some d.2 } ∧
    DeferInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩,
                        defers := rest, cap := some d.2 } ∧
    EscInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩,
                      defers := rest, cap := some d.2 } ∧
    LoopInv p { s with blk := e, idx := 0, prev := s.blk, ret := some ⟨s.blk, s.idx, s.prev⟩,
                       defers := rest, cap := some d.2 } := by
  obtain ⟨be, hbe, hcl, hpr⟩ := Prog.wf_defer hwf hop
  have hnc : p.cloOf s.blk = false := h.clo.1 hret
  have hbc : b.clo = false := by simpa [Prog.cloOf, hb] using hnc
  have hfs : s.fpt = (s.blk, s.idx) := by simp [St.fpt, hret]
  have hdm : d ∈ s.defers := by rw [hdf]; exact List.mem_cons_self ..
  obtain ⟨e', bd, id, hop', hpt, hA⟩ := hd.defers d hdm
  rw [hop] at hop'
  cases hop'
  rw [hfs] at hA
  obtain ⟨c, hc, hcd, e'', hmk, hdop⟩ := hl.defers d hdm
  rw [hop] at hdop
  cases hdop
  obtain ⟨e3, bm, im, hmk', hptm, hS, hEA⟩ := he.esc c hc
  rw [hmk] at hmk'
  cases hmk'
  rw [hfs] at hEA
  have hlen : b.instrs.length ≤ s.idx := List.getElem?_eq_none_iff.1 hi
  have hbd : p.cloOf bd = false := (Prog.cloOf_blocksAfter hwf hA.1).symm.trans hnc
  have hretb : s.blk ∈ p.returnsAfter bd := by
    unfold Prog.returnsAfter
    refine List.mem_filter.2 ⟨hA.1, ?_⟩
    simp [hb, hs]
  have hcap : s.cap = none := h.cap.fn hret
  refine ⟨⟨h.prov, ⟨?_⟩, h.log.of_ext rfl rfl rfl (new := []) (by simp), ?_, ?_,
    ⟨fun hh => by simp at hh, fun c' hc' => ?_⟩⟩, ?_, ?_, ?_⟩
  · intro P E l hP hE hD
    replace hD : P.Denotes s.iv d.2 l := by simpa [St.einst] using hD
    have htop : ∀ o, o ∈ p.deferredOut Guards.real P E (p.topOfW Guards.real P E (p.topMain Guards.real E)) e →
        o ∈ p.outAt Guards.real P E e 0 := by
      intro o h1
      have hck : Guards.real.capturedKnown = true := rfl
      have hnr : Guards.real.nestedRuns = true := rfl
      simp only [Prog.outAt, hbe, Prog.walkFrom, Prog.topOf, hnr, ↓reduceIte]
      unfold Prog.topOfW
      simp only [hbe, hcl, hpr, List.isEmpty_nil, Bool.and_self, ↓reduceIte, hck]
      exact Out.mem_union.2 (Or.inr (Out.mem_union.2 (Or.inl h1)))
    cases hloop : p.inLoop P.root with
    | true =>
      have hc1 := (hEA P E hP hE).1
      rw [hcd] at hc1
      exact (hc1.mono fun o ho => htop o (Prog.mem_deferredOut_loop (Prog.escFrom_deferred hwf hptm hop hpt hbd) hop hpt hbd hloop ho)) l hD
    | false =>
      have hD' : P.Denotes s.iv s.inst l :=
        ⟨hD.1, hl.esc c hc P.root l.obj hloop (by rw [hcd]; exact hD.2.1), hD.2.2⟩
      have hcells : Cells p s P (p.deferOut Guards.real P E (p.topOfW Guards.real P E (p.topMain Guards.real E))
          (bd, id)) := by
        unfold Prog.deferOut
        have hdt : Guards.real.deferThrough = true := rfl
        simp only [hdt, ↓reduceIte, Prog.topOfW_main hbd]
        cases hDt : p.dTable Guards.real P bd (p.topMain Guards.real E bd) with
        | some D =>
          refine (hA.2 P E D hP hE hDt).mono fun o ho => ?_
          have hid : s.blk = bd → id < s.idx := by
            rintro rfl
            obtain ⟨blk', hb', hx'⟩ := Prog.pointOf_instr hpt
            rw [hb] at hb'
            cases hb'
            have := (List.getElem?_eq_some_iff.1 hx').1
            omega
          exact mem_foldr_union hretb (Prog.dOutAt_end hDt hb hlen hid ho)
        | none =>
          have hs' : p.stable Guards.real P E = true := by
            unfold Prog.table at hE
            exact Prog.fixTable_stable _ _ _ hE
          refine (h.mem.cell.cells (h.einst hret) hP hE).mono fun o ho => ?_
          exact mem_foldr_union hretb (Prog.outAt_end hs' hb s.idx hlen ho)
      exact (hcells.mono fun o ho => htop o (Prog.mem_deferredOut hop hpt (by simp [hloop]) ho)) l hD'
  · simp [Prog.cloOf, hbe, hcl]
  · intro f hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact ⟨hnc, h.mem.cell.congr rfl (by simp [St.einst, hcap]) rfl⟩
  · simp only [Option.some.injEq] at hc'
    subst hc'
    rw [← hcd]
    exact hS.2
  · refine ⟨fun y hy => ?_⟩
    obtain ⟨e', bd', id', hop', hpt', hA'⟩ := hd.defers y (by rw [hdf]; exact List.mem_cons_of_mem _ hy)
    rw [hfs] at hA'
    exact ⟨e', bd', id', hop', hpt', by simp only [St.fpt]; exact hA'.congr rfl rfl rfl⟩
  · exact he.same rfl rfl rfl (by simp [St.fpt, hret]) rfl (Nat.le_refl _) ⟨[], by simp⟩
  · exact hl.sub rfl (by simp [St.fpt, hret]) rfl (fun y hy => by rw [hdf]; exact List.mem_cons_of_mem _ hy)

end ZerologLintCtx
