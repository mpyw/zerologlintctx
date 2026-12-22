import ZerologLintCtx.NestedDefer

/-!
# A silent terminator has context on every path

`Memory.lean` keeps `RunInv` over every step of a run: what the log owes the
graph (`Prov`), what the walk back from a load finds (`MemInv`), and what the
cells of memory came from (`MemLog`). This file runs the steps together and
states the claim: when the trace of the receiver of a terminator is `yes`,
every value that a run gives it is fine.
-/

namespace ZerologLintCtx

open Verdict

/-- One step of a run keeps the invariant, what it owes each `defer` that ran
and each closure it made, what it keeps of the variables they captured, where a
nested closure returns to, and what it owes each `defer` of a body. -/
theorem RunInv.step {p : Prog} {s t : St} (hwf : p.wf = true) (h : RunInv p s) (hd : DeferInv p s)
    (he : EscInv p s) (hl : LoopInv p s) (hk : BackInv p s) (hq : BDeferInv p s) (ht : t ∈ p.step s) :
    RunInv p t ∧ DeferInv p t ∧ EscInv p t ∧ LoopInv p t ∧ BackInv p t ∧ BDeferInv p t := by
  rcases List.mem_append.1 ht with ht | ht
  rotate_left
  · obtain ⟨h1, h2, h3⟩ := RunInv.escRun hwf h hd he ht
    exact ⟨h1, h2, h3, hl.escRun ht, hk.escRun ht, hq.escRun ht⟩
  -- A step that leaves what a nested closure returns to as it is.
  have kSame : ∀ (t : St), t.back = s.back → t.ret = s.ret → t.mem = s.mem → t.einst = s.einst →
      t.iv = s.iv → BackInv p t := fun t h1 h2 h3 h4 h5 => hk.step_of (Or.inr ⟨h1, h2, h3, h4, h5⟩)
  -- An instruction that leaves memory as it is and that the walk passes.
  have skipTr : ∀ (t : St) (x : Nat), (∀ P, p.effG Guards.real P x = .skip) → t.mem = s.mem →
      t.inst = s.inst → t.iv = s.iv → ∀ P outs, P ∈ p.loadPlaces → Cells p s P outs →
        Cells p t P ((p.effG Guards.real P x).apply outs) := by
    intro t x hx hm hi hv P outs _ hc
    rw [hx P]
    exact hc.congr hm hi hv
  have bodySame : ∀ (t : St), t.ret = s.ret → t.mem = s.mem → t.inst = s.inst → t.iv = s.iv →
      ∀ f, s.ret = some f → t.fpt = s.fpt ∧ t.mem = s.mem ∧ t.inst = s.inst ∧ t.iv = s.iv := by
    intro t hr hm hi hv f hf
    refine ⟨?_, hm, hi, hv⟩
    simp [St.fpt, hr, hf]
  have mainNext : ∀ (t : St), t.ret = s.ret → t.blk = s.blk → t.idx = s.idx + 1 →
      s.ret = none → t.fpt = (s.blk, s.idx + 1) := by
    intro t hr hb hi hn
    simp [St.fpt, hr, hn, hb, hi]
  unfold Prog.stepIn at ht
  cases hb : p.blocks[s.blk]? with
  | none => simp [hb] at ht
  | some b =>
    simp only [hb] at ht
    cases hi : b.instrs[s.idx]? with
    | some x =>
      simp only [hi] at ht
      split at ht
      · rename_i e hop
        split at ht
        · rename_i hpt
          split at ht
          · rename_i hr
            simp only [List.mem_singleton] at ht
            subst ht
            have htr := skipTr _ x (fun P => Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh)
              (fun hh => by rw [hop] at hh; cases hh)) rfl rfl rfl
            refine ⟨h.call hwf hb hi hop hpt hr, hd.instr hb hi (fun e' hh => by rw [hop] at hh; cases hh) rfl
              (fun _ => by simp [St.fpt]) (fun f hf => by rw [hr] at hf; cases hf) htr,
              he.instr rfl (Nat.le_refl _) ⟨[], by simp⟩ (fun _ => by simp [St.fpt])
              (fun f hf => by rw [hr] at hf; cases hf)
              (fun _ _ _ _ _ hA => hA.skip hb hi (fun k hh => by rw [hop] at hh; cases hh) rfl rfl rfl),
              hl.instr rfl rfl rfl (fun _ => by simp [St.fpt]) (fun f hf => by rw [hr] at hf; cases hf),
              hk.step_of (Or.inl (hk.none_of hr)), hq.main hr rfl⟩
          · rename_i f hr hbk
            simp only [List.mem_singleton] at ht
            subst ht
            obtain ⟨h1, h2⟩ := h.callIn hwf hb hi hop hpt hr
            have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
              Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
            exact ⟨h1, hd.same rfl rfl rfl (by simp [St.fpt, hr]) rfl,
              he.same rfl rfl rfl (by simp [St.fpt, hr]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
              hl.sub rfl (by simp [St.fpt, hr]) rfl (fun d hd => hd), h2,
              hq.advance hb hi (fun e' hh => by rw [hop] at hh; cases hh) hskip hbk (by simp [St.bpt]) rfl rfl
                rfl rfl rfl⟩
          · simp at ht
        · simp at ht
      · rename_i e hop
        have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
          Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
        split at ht
        · rename_i hpt
          split at ht
          · rename_i hr
            split at ht
            · rename_i c hfind
              simp only [List.mem_singleton] at ht
              subst ht
              refine ⟨?_, hd.defer hwf h hb hi hop hpt hr c.2, he.instr rfl (Nat.le_refl _) ⟨[], by simp⟩
                (fun hn => by simp [St.fpt, hn]) (fun f hf => by rw [hr] at hf; cases hf)
                (fun _ _ _ _ _ hA => hA.skip hb hi (fun k hh => by rw [hop] at hh; cases hh) rfl rfl rfl),
                hl.defer hop hfind hr, hk.step_of (Or.inl (hk.none_of hr)), hq.main hr rfl⟩
              refine ⟨h.prov, h.mem.congr rfl rfl rfl fun P E => ?_, h.log.of_ext rfl rfl rfl (new := []) (by simp),
                h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩
              show p.outAt Guards.real P E s.blk (s.idx + 1) = _
              rw [Prog.outAt_succ hb hi, hskip]
              rfl
            · simp at ht
          · -- A `defer` of a nested closure in a body: the run only goes on.
            rename_i f hr hbk
            simp only [List.mem_singleton] at ht
            subst ht
            refine ⟨?_, hd.same rfl rfl rfl (by simp [St.fpt, hr]) rfl,
              he.same rfl rfl rfl (by simp [St.fpt, hr]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
              hl.sub rfl (by simp [St.fpt, hr]) rfl (fun d hd => hd), kSame _ rfl rfl rfl rfl rfl,
              hq.defer hwf h hb hi hop hpt hr hbk⟩
            refine ⟨h.prov, h.mem.congr rfl rfl rfl fun P E => ?_, h.log.of_ext rfl rfl rfl (new := []) (by simp),
              h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩
            show p.outAt Guards.real P E s.blk (s.idx + 1) = _
            rw [Prog.outAt_succ hb hi, hskip]
            rfl
          · simp at ht
        · simp at ht
      · rename_i e hop
        split at ht
        · rename_i hpt
          have hskip : ∀ P, p.effG Guards.real P x = .skip := fun P =>
            Prog.effG_skip (fun a v hh => by rw [hop] at hh; cases hh) (fun hh => by rw [hop] at hh; cases hh)
          split at ht
          · rename_i hr
            simp only [List.mem_singleton] at ht
            subst ht
            refine ⟨?_, hd.instr hb hi (fun e' hh => by rw [hop] at hh; cases hh) rfl
              (fun hn => by simp [St.fpt, hn]) (fun f hf => by rw [hr] at hf; cases hf)
              (skipTr _ x hskip rfl rfl rfl), he.made h hb hi hop hpt hr, hl.closure x hr,
              hk.step_of (Or.inl (hk.none_of hr)), hq.main hr rfl⟩
            refine ⟨h.prov, h.mem.congr rfl rfl rfl fun P E => ?_, h.log.of_ext rfl rfl rfl (new := []) (by simp),
              h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩
            show p.outAt Guards.real P E s.blk (s.idx + 1) = _
            rw [Prog.outAt_succ hb hi, hskip]
            rfl
          · -- A nested closure made in a body: the run only goes on.
            rename_i f hr
            simp only [List.mem_singleton] at ht
            subst ht
            refine ⟨?_, hd.same rfl rfl rfl (by simp [St.fpt, hr]) rfl,
              he.same rfl rfl rfl (by simp [St.fpt, hr]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
              hl.sub rfl (by simp [St.fpt, hr]) rfl (fun d hd => hd), kSame _ rfl rfl rfl rfl rfl,
              hq.next hb hi (fun e' hh => by rw [hop] at hh; cases hh) hskip rfl rfl rfl rfl rfl rfl rfl rfl⟩
            refine ⟨h.prov, h.mem.congr rfl rfl rfl fun P E => ?_, h.log.of_ext rfl rfl rfl (new := []) (by simp),
              h.clo, h.frame_keep rfl rfl rfl rfl, h.cap.keep rfl rfl (new := []) (by simp)⟩
            show p.outAt Guards.real P E s.blk (s.idx + 1) = _
            rw [Prog.outAt_succ hb hi, hskip]
            rfl
        · simp at ht
      · rename_i hnc hnd hnk
        have hnd' : ∀ e, p.ops[x]? ≠ some (.deferFn e) := fun e hh => hnd e hh
        by_cases hm : (p.ops[x]?).any Op.isMem = true
        · simp only [hm, ↓reduceIte, List.mem_map] at ht
          obtain ⟨t0, ht0, rfl⟩ := ht
          unfold Prog.execMem at ht0
          cases hop : p.ops[x]? with
          | none => simp [hop] at ht0
          | some op =>
            simp only [hop] at ht0
            cases op with
            | root k =>
              cases k with
              | true =>
                dsimp only at ht0
                split at ht0
                · rename_i hpt
                  simp only [List.mem_singleton] at ht0
                  subst ht0
                  have hret : s.ret = none :=
                    h.clo.2 (Prog.wf_instr_main hwf hb hi (Or.inr hop))
                  exact ⟨h.root hwf hb hi hop, hd.instr hb hi hnd' rfl (mainNext _ rfl rfl rfl)
                    (fun f hf => by rw [hret] at hf; cases hf) (fun P outs _ hc => Cells.root h hop hc),
                    he.instr rfl (by simp) ⟨[(x, .nil)], rfl⟩ (mainNext _ rfl rfl rfl)
                    (fun f hf => by rw [hret] at hf; cases hf) (fun _ _ _ _ hS hA => hA.root hS hb hi),
                    hl.root hop hpt hret, hk.step_of (Or.inl (hk.none_of hret)), hq.main hret rfl⟩
                · simp at ht0
              | false => simp at ht0
            | store a v =>
              dsimp only at ht0
              split at ht0
              · rename_i l orc' w hev hw
                simp only [List.mem_singleton] at ht0
                subst ht0
                have hret : s.ret = none :=
                  h.clo.2 (Prog.wf_instr_main hwf hb hi (Or.inl ⟨a, v, hop⟩))
                exact ⟨h.store hwf hb hi hop hev hw, hd.instr hb hi hnd' rfl (mainNext _ rfl rfl rfl)
                  (fun f hf => by rw [hret] at hf; cases hf) (fun P outs hP hc => Cells.store hwf hop hev hP hc),
                  he.instr rfl (Nat.le_refl _) ⟨[], by simp⟩ (mainNext _ rfl rfl rfl)
                  (fun f hf => by rw [hret] at hf; cases hf) (fun _ _ _ _ _ hA => hA.store hwf hb hi hop hev),
                  hl.instr rfl rfl rfl (mainNext _ rfl rfl rfl) (fun f hf => by rw [hret] at hf; cases hf),
                  hk.step_of (Or.inl (hk.none_of hret)), hq.main hret rfl⟩
              · simp at ht0
            | load a =>
              have hsk : ∀ P, p.effG Guards.real P x = .skip := fun P => Prog.effG_real_skip_load hop
              have hnrl : ∀ k, p.ops[x]? ≠ some (.root k) := fun k hh => by rw [hop] at hh; cases hh
              dsimp only at ht0
              split at ht0
              · rename_i hpt
                split at ht0
                · simp at ht0
                · rename_i l orc' hev
                  split at ht0
                  · rename_i c hc
                    simp only [List.mem_singleton] at ht0
                    subst ht0
                    exact ⟨h.load hb hi hop hpt hev (Or.inl ⟨c, hc, rfl⟩), hd.instr hb hi hnd' rfl
                      (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl) (skipTr _ x hsk rfl rfl rfl),
                        he.instr rfl (Nat.le_refl _) ⟨_, rfl⟩ (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl)
                        (fun _ _ _ _ _ hA => hA.skip hb hi hnrl rfl rfl rfl),
                        hl.instr rfl rfl rfl (mainNext _ rfl rfl rfl) (fun f hf => by simp [St.fpt, hf]),
                        kSame _ rfl rfl rfl rfl rfl, hq.next hb hi hnd' hsk rfl rfl rfl rfl rfl rfl rfl rfl⟩
                  · rename_i hnone
                    split at ht0
                    · simp only [List.mem_singleton] at ht0
                      subst ht0
                      exact ⟨h.load hb hi hop hpt hev (Or.inr ⟨hnone, fun _ => rfl⟩), hd.instr hb hi hnd' rfl
                        (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl) (skipTr _ x hsk rfl rfl rfl),
                        he.instr rfl (Nat.le_refl _) ⟨_, rfl⟩ (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl)
                        (fun _ _ _ _ _ hA => hA.skip hb hi hnrl rfl rfl rfl),
                        hl.instr rfl rfl rfl (mainNext _ rfl rfl rfl) (fun f hf => by simp [St.fpt, hf]),
                        kSame _ rfl rfl rfl rfl rfl, hq.next hb hi hnd' hsk rfl rfl rfl rfl rfl rfl rfl rfl⟩
                    · rename_i hnr
                      simp only [List.mem_map] at ht0
                      obtain ⟨v, _, rfl⟩ := ht0
                      exact ⟨h.load hb hi hop hpt hev (Or.inr ⟨hnone, fun hr => absurd hr hnr⟩),
                        hd.instr hb hi hnd' rfl (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl)
                        (skipTr _ x hsk rfl rfl rfl),
                        he.instr rfl (Nat.le_refl _) ⟨_, rfl⟩ (mainNext _ rfl rfl rfl) (bodySame _ rfl rfl rfl rfl)
                        (fun _ _ _ _ _ hA => hA.skip hb hi hnrl rfl rfl rfl),
                        hl.instr rfl rfl rfl (mainNext _ rfl rfl rfl) (fun f hf => by simp [St.fpt, hf]),
                        kSame _ rfl rfl rfl rfl rfl, hq.next hb hi hnd' hsk rfl rfl rfl rfl rfl rfl rfl rfl⟩
              · simp at ht0
            | _ => simp [hop, Op.isMem] at hm
        · have hm' : (p.ops[x]?).any Op.isMem = false := by simpa using hm
          simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_map] at ht
          obtain ⟨log', hlog, rfl⟩ := ht
          have hnrx : ∀ k, p.ops[x]? ≠ some (.root k) := by
            intro k hk
            cases k
            · simp [Prog.exec, hk] at hlog
            · simp [hk, Op.isMem] at hm'
          obtain ⟨new, hnew⟩ := Prog.exec_ext hlog
          exact ⟨h.exec hwf hb hi hm' hlog, hd.instr hb hi hnd' rfl (mainNext _ rfl rfl rfl)
            (bodySame _ rfl rfl rfl rfl) (skipTr _ x (fun P => Prog.effG_real_skip hm') rfl rfl rfl),
            he.instr rfl (Nat.le_refl _) ⟨new, hnew⟩ (mainNext _ rfl rfl rfl)
            (bodySame _ rfl rfl rfl rfl) (fun _ _ _ _ _ hA => hA.skip hb hi hnrx rfl rfl rfl),
            hl.instr rfl rfl rfl (mainNext _ rfl rfl rfl) (fun f hf => by simp [St.fpt, hf]),
            kSame _ rfl rfl rfl rfl rfl,
            hq.next hb hi hnd' (fun P => Prog.effG_real_skip hm') rfl rfl rfl rfl rfl rfl rfl rfl⟩
    | none =>
      simp only [hi] at ht
      split at ht
      · rename_i hse
        split at ht
        · rename_i f hf
          split at ht
          · rename_i g hbk
            simp only [List.mem_singleton] at ht
            subst ht
            exact ⟨h.retIn hk hbk, hd.same rfl rfl rfl (by simp [St.fpt, hf]) rfl,
              he.same rfl rfl rfl (by simp [St.fpt, hf]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
              hl.sub rfl (by simp [St.fpt, hf]) rfl (fun d hd => hd), hk.step_of (Or.inl rfl),
              hq.same rfl rfl rfl (by simp [St.bpt, hbk]) (fun d hd => hd) (fun h0 => by simp [hf] at h0)⟩
          · rename_i hbk
            split at ht
            · rename_i d rest hdf
              split at ht
              · rename_i e hop
                simp only [List.mem_singleton] at ht
                subst ht
                obtain ⟨a1, a2, a3⟩ := RunInv.popIn hwf h hq hb hi (by simpa using hse) hf hbk hdf hop
                exact ⟨a1, hd.same rfl rfl rfl (by simp [St.fpt, hf]) rfl,
                  he.same rfl rfl rfl (by simp [St.fpt, hf]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
                  hl.sub rfl (by simp [St.fpt, hf]) rfl (fun d hd => hd), a2, a3⟩
              · simp at ht
            · rename_i hdf
              simp only [List.mem_singleton] at ht
              subst ht
              exact ⟨h.ret hf, hd.same rfl rfl rfl (by simp [St.fpt, hf]) rfl,
                he.same rfl rfl rfl (by simp [St.fpt, hf]) rfl (Nat.le_refl _) ⟨[], by simp⟩,
                hl.sub rfl (by simp [St.fpt, hf]) rfl (fun d hd => hd), hk.step_of (Or.inl hbk),
                BDeferInv.empty hdf⟩
        · rename_i hret
          split at ht
          · rename_i y rest hdf
            split at ht
            · rename_i e hop
              simp only [List.mem_singleton] at ht
              subst ht
              obtain ⟨a1, a2, a3, a4⟩ := RunInv.pop hwf h hd he hl hb hi (by simpa using hse) hret hdf hop
              exact ⟨a1, a2, a3, a4, hk.step_of (Or.inl (hk.none_of hret)), hq.main hret rfl⟩
            · simp at ht
          · simp at ht
      · simp only [List.mem_filterMap] at ht
        obtain ⟨t', ht', hbt'⟩ := ht
        cases hbt : p.blocks[t']? with
        | none => simp [hbt] at hbt'
        | some bt =>
          simp only [hbt] at hbt'
          split at hbt'
          rotate_left
          · cases hbt'
          simp only [Option.some.injEq] at hbt'
          subst hbt'
          refine ⟨h.block hwf hb hi ht' hbt, ?_⟩
          have hqb : BDeferInv p { s with blk := t', idx := 0, prev := s.blk, log := s.log ++ p.phiEntries bt s.blk s.log } := by
            cases hbk : s.back with
            | none => exact hq.block hwf hb hi ht' hbt hbk (by simp [St.bpt]) rfl rfl rfl rfl rfl
            | some g =>
              exact hq.same rfl rfl rfl (by simp [St.bpt, hbk]) (fun d hd => hd) (fun h0 => hq.fn h0)
          refine (fun (hA : DeferInv p _ ∧ EscInv p _ ∧ LoopInv p _ ∧ BackInv p _) =>
            ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hqb⟩) ?_
          cases hret : s.ret with
          | some f => exact ⟨hd.same rfl rfl rfl (by simp [St.fpt, hret]) rfl,
              he.same rfl rfl rfl (by simp [St.fpt, hret]) rfl (Nat.le_refl _) ⟨_, rfl⟩,
              hl.sub rfl (by simp [St.fpt, hret]) rfl (fun d hd => hd), kSame _ rfl (by simp [hret]) rfl rfl rfl⟩
          | none => exact ⟨hd.block hwf hb hi ht' hbt rfl rfl rfl rfl hret (by simp [St.fpt]),
              he.block hwf hb (List.getElem?_eq_none_iff.1 hi) ht' rfl rfl rfl rfl (Nat.le_refl _) ⟨_, rfl⟩ hret
                (by simp [St.fpt]),
              hl.block hwf hb ht' rfl rfl rfl hret (by simp [St.fpt]), kSame _ rfl (by simp [hret]) rfl rfl rfl⟩

/-- Every run keeps the invariant. -/
theorem Reach.inv {p : Prog} (hwf : p.wf = true) {s : St} (h : Reach p s) :
    RunInv p s ∧ DeferInv p s ∧ EscInv p s ∧ LoopInv p s ∧ BackInv p s ∧ BDeferInv p s := by
  induction h with
  | init iv orc => exact ⟨RunInv.init hwf iv orc, DeferInv.init p iv orc, EscInv.init p iv orc, LoopInv.init p iv orc,
      BackInv.init p iv orc, BDeferInv.init p iv orc⟩
  | step _ ht ih => exact ih.1.step hwf ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2 ht

/-- Every run owes the graph what it asks. -/
theorem Reach.prov {p : Prog} (hwf : p.wf = true) {s : St} (h : Reach p s) :
    Prov p.graph owner okAt s.log :=
  (h.inv hwf).1.prov

/-- Every path of `p` that gives the value `r` gives it a fine one, for every
source: a nil event, which logs nothing, or a value that has a context. For
the receiver of a terminator, that is a terminator that has context on every
path. -/
def Prog.AllFine (p : Prog) (r : Nat) : Prop :=
  ∀ s, Reach p s → ∀ v, lookup s.log r = some v → v.ok Sources.all

/-- **A silent terminator has context on every path.** When the trace of the
receiver `r` of a terminator is `yes`, every value that any run of the
program gives `r` is fine for every source: it is a nil event, which logs
nothing, or it has a context. The program may have loops, and Phis that lead
back to themselves, which the trace takes as `neutral`; the trace may be the
answer of `some` too (`Prov.sound`). The program may store events and loggers
in fields, behind pointers and in slices, and read them back: the load of a
cell is a Phi of what the walk back from it finds (`MemInv`). -/
theorem silent_sound (p : Prog) (hwf : p.wf = true) {r : Nat} (h : p.verdictAt r = yes) :
    p.AllFine r := by
  intro s hs v hv
  obtain ⟨j, hj⟩ := lookup_spec hv
  have hP := hs.prov hwf
  have := hP.sound_top (n := nodeId r TraceState.event false) (k := j) (v := v)
    (by rw [owner_nodeId]; exact hj) h
  simpa [okAt, stateOf_nodeId, TraceState.event] using this

end ZerologLintCtx
