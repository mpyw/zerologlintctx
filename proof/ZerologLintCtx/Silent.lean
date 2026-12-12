import ZerologLintCtx.Memory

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

/-- One step of a run keeps the invariant. -/
theorem RunInv.step {p : Prog} {s t : St} (hwf : p.wf = true) (h : RunInv p s) (ht : t ∈ p.step s) :
    RunInv p t := by
  unfold Prog.step at ht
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
        · rename_i hc
          simp only [List.mem_singleton] at ht
          subst ht
          exact h.call hwf hb hi hop hc.1 hc.2
        · simp at ht
      · rename_i hnc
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
                simp only [List.mem_singleton] at ht0
                subst ht0
                exact h.root hwf hb hi hop
              | false => simp at ht0
            | store a v =>
              dsimp only at ht0
              split at ht0
              · rename_i l orc' w hev hw
                simp only [List.mem_singleton] at ht0
                subst ht0
                exact h.store hwf hb hi hop hev hw
              · simp at ht0
            | load a =>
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
                    exact h.load hb hi hop hpt hev (Or.inl ⟨c, hc, rfl⟩)
                  · rename_i hnone
                    split at ht0
                    · simp only [List.mem_singleton] at ht0
                      subst ht0
                      exact h.load hb hi hop hpt hev (Or.inr ⟨hnone, fun _ => rfl⟩)
                    · rename_i hnr
                      simp only [List.mem_map] at ht0
                      obtain ⟨v, _, rfl⟩ := ht0
                      exact h.load hb hi hop hpt hev (Or.inr ⟨hnone, fun hr => absurd hr hnr⟩)
              · simp at ht0
            | _ => simp [hop, Op.isMem] at hm
        · have hm' : (p.ops[x]?).any Op.isMem = false := by simpa using hm
          simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_map] at ht
          obtain ⟨log', hlog, rfl⟩ := ht
          exact h.exec hwf hb hi hm' hlog
    | none =>
      simp only [hi] at ht
      split at ht
      · split at ht
        · rename_i f hf
          simp only [List.mem_singleton] at ht
          subst ht
          exact h.ret hf
        · simp at ht
      · simp only [List.mem_filterMap] at ht
        obtain ⟨t', ht', hbt'⟩ := ht
        cases hbt : p.blocks[t']? with
        | none => simp [hbt] at hbt'
        | some bt =>
          simp only [hbt, Option.some.injEq] at hbt'
          subst hbt'
          exact h.block hwf hb hi ht' hbt

/-- Every run keeps the invariant. -/
theorem Reach.inv {p : Prog} (hwf : p.wf = true) {s : St} (h : Reach p s) : RunInv p s := by
  induction h with
  | init iv orc => exact RunInv.init hwf iv orc
  | step _ ht ih => exact ih.step hwf ht

/-- Every run owes the graph what it asks. -/
theorem Reach.prov {p : Prog} (hwf : p.wf = true) {s : St} (h : Reach p s) :
    Prov p.graph owner okAt s.log :=
  (h.inv hwf).prov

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
