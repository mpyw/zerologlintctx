/-!
# Verdicts

What a trace answers for a value, and the rules that combine the answers of
several sources. It is `internal/chain/verdict.go`, whose doc comments say
the same in Go. `docs/ARCHITECTURE.md` "Verdicts" gives the tables.

`all` merges the sources a value may be (the edges of a Phi, the stores that
reach a load, the calls of a func literal): every one must have context.
`some` and `or` merge the ways to find one value, any of which will do.
Both stop early in Go, and the loops below stop where the Go loops do.
-/

namespace ZerologLintCtx

/-- `verdict`, `verdict.go:18-32`. `neutral` is the zero value there, so it
is what a `verdict` that was never set holds. -/
inductive Verdict where
  /-- A value that adds no source: a nil event, or a value whose trace is in
  progress. -/
  | neutral
  /-- A value that has context. -/
  | yes
  /-- A value that has no context, or that is not known. -/
  | no
  deriving DecidableEq, Repr

namespace Verdict

/-- `verdictOf`, `verdict.go:34-40`. -/
def ofBool : Bool → Verdict
  | true => yes
  | false => no

/-- `all`'s loop, `verdict.go:46-57`: `result` is the variable it keeps,
which starts as `neutral`. It returns `no` at the first `no`, so the sources
after it are not traced, and sets `result` to `yes` at a `yes`. -/
def allFrom : Verdict → List Verdict → Verdict
  | result, [] => result
  | _, no :: _ => no
  | _, yes :: vs => allFrom yes vs
  | result, neutral :: vs => allFrom result vs

/-- `all`, `verdict.go:46`: `no` when one source is `no`, `yes` when there is
at least one `yes` and the rest are `neutral`, and `neutral` when every one
is. -/
protected def all (vs : List Verdict) : Verdict := allFrom neutral vs

/-- `some`'s loop, `verdict.go:64-75`: the mirror of `allFrom`, which returns
at the first `yes`. -/
def someFrom : Verdict → List Verdict → Verdict
  | result, [] => result
  | _, yes :: _ => yes
  | _, no :: vs => someFrom no vs
  | result, neutral :: vs => someFrom result vs

/-- `some`, `verdict.go:64`: `yes` when one way is `yes`, `no` when there is
at least one `no` and the rest are `neutral`, and `neutral` when every one
is. -/
protected def some (vs : List Verdict) : Verdict := someFrom neutral vs

/-- `or`, `verdict.go:77-84`. `next` is the verdict the Go func gives. Go
does not call it when `v` is `yes`, which this does not model: only what it
returns is. -/
protected def or (v next : Verdict) : Verdict :=
  if v = yes then yes else Verdict.some [v, next]

/-- At a terminator only `yes` counts: the chain is reported otherwise,
`neutral` included (`docs/ARCHITECTURE.md` "Verdicts", `checker.go:103-111`,
`tracing.go:130-132`, `tracing.go:568-571`). -/
def reported (v : Verdict) : Bool := v != yes

/-- The two verdicts swapped, which turns `all` into `some`. -/
def swap : Verdict → Verdict
  | neutral => neutral
  | yes => no
  | no => yes

/-- `all` as a binary operation: the step of its loop once `result` is
folded in. -/
def mergeAll : Verdict → Verdict → Verdict
  | no, _ => no
  | _, no => no
  | yes, _ => yes
  | _, yes => yes
  | neutral, neutral => neutral

/-- `some` as a binary operation. -/
def mergeSome : Verdict → Verdict → Verdict
  | yes, _ => yes
  | _, yes => yes
  | no, _ => no
  | _, no => no
  | neutral, neutral => neutral

/-! ## The loops, as sets of verdicts

Each loop answers from which verdicts occur in its list, not from their order
or how often they occur. That one statement gives every order fact below. -/

theorem allFrom_eq (r : Verdict) (vs : List Verdict) :
    allFrom r vs = if no ∈ vs then no else if yes ∈ vs then yes else r := by
  induction vs generalizing r with
  | nil => simp [allFrom]
  | cons v vs ih =>
    cases v <;> simp [allFrom, ih] <;> split <;> simp_all

theorem all_eq (vs : List Verdict) :
    Verdict.all vs = if no ∈ vs then no else if yes ∈ vs then yes else neutral :=
  allFrom_eq neutral vs

theorem someFrom_eq (r : Verdict) (vs : List Verdict) :
    someFrom r vs = if yes ∈ vs then yes else if no ∈ vs then no else r := by
  induction vs generalizing r with
  | nil => simp [someFrom]
  | cons v vs ih =>
    cases v <;> simp [someFrom, ih] <;> split <;> simp_all

theorem some_eq (vs : List Verdict) :
    Verdict.some vs = if yes ∈ vs then yes else if no ∈ vs then no else neutral :=
  someFrom_eq neutral vs

theorem foldl_mergeAll_eq (r : Verdict) (vs : List Verdict) :
    vs.foldl mergeAll r =
      if no ∈ vs ∨ r = no then no else if yes ∈ vs ∨ r = yes then yes else neutral := by
  induction vs generalizing r with
  | nil => cases r <;> simp
  | cons v vs ih =>
    cases v <;> cases r <;> simp [mergeAll, ih]

theorem foldl_mergeSome_eq (r : Verdict) (vs : List Verdict) :
    vs.foldl mergeSome r =
      if yes ∈ vs ∨ r = yes then yes else if no ∈ vs ∨ r = no then no else neutral := by
  induction vs generalizing r with
  | nil => cases r <;> simp
  | cons v vs ih =>
    cases v <;> cases r <;> simp [mergeSome, ih]

/-- The loop is the fold of the binary operation: stopping at the first `no`
changes which sources are traced, never the answer. -/
theorem all_eq_foldl (vs : List Verdict) : Verdict.all vs = vs.foldl mergeAll neutral := by
  rw [all_eq, foldl_mergeAll_eq]
  simp

theorem some_eq_foldl (vs : List Verdict) : Verdict.some vs = vs.foldl mergeSome neutral := by
  rw [some_eq, foldl_mergeSome_eq]
  simp

/-! ## The binary operations are semilattice joins

What the tracer relies on when it merges the answers of sources in whatever
order its walk meets them, merges a source it already merged, or merges a
group that was merged before. -/

theorem mergeAll_comm (a b : Verdict) : mergeAll a b = mergeAll b a := by
  cases a <;> cases b <;> rfl

theorem mergeAll_assoc (a b c : Verdict) :
    mergeAll (mergeAll a b) c = mergeAll a (mergeAll b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mergeAll_idem (a : Verdict) : mergeAll a a = a := by
  cases a <;> rfl

/-- A source that adds nothing, such as a nil event or a value in progress. -/
theorem mergeAll_neutral_left (a : Verdict) : mergeAll neutral a = a := by
  cases a <;> rfl

theorem mergeAll_neutral_right (a : Verdict) : mergeAll a neutral = a := by
  cases a <;> rfl

theorem mergeAll_no_left (a : Verdict) : mergeAll no a = no := by
  cases a <;> rfl

theorem mergeAll_no_right (a : Verdict) : mergeAll a no = no := by
  cases a <;> rfl

theorem mergeSome_comm (a b : Verdict) : mergeSome a b = mergeSome b a := by
  cases a <;> cases b <;> rfl

theorem mergeSome_assoc (a b c : Verdict) :
    mergeSome (mergeSome a b) c = mergeSome a (mergeSome b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mergeSome_idem (a : Verdict) : mergeSome a a = a := by
  cases a <;> rfl

theorem mergeSome_neutral_left (a : Verdict) : mergeSome neutral a = a := by
  cases a <;> rfl

theorem mergeSome_neutral_right (a : Verdict) : mergeSome a neutral = a := by
  cases a <;> rfl

theorem mergeSome_yes_left (a : Verdict) : mergeSome yes a = yes := by
  cases a <;> rfl

theorem swap_swap (a : Verdict) : swap (swap a) = a := by
  cases a <;> rfl

/-- `some` is `all` with `yes` and `no` exchanged: each fact about one is a
fact about the other. -/
theorem mergeSome_eq_swap (a b : Verdict) :
    mergeSome a b = swap (mergeAll (swap a) (swap b)) := by
  cases a <;> cases b <;> rfl

theorem some_eq_swap_all (vs : List Verdict) :
    Verdict.some vs = swap (Verdict.all (vs.map swap)) := by
  rw [some_eq, all_eq]
  have h : ∀ v : Verdict, (v ∈ vs.map swap ↔ swap v ∈ vs) := fun v => by
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      rw [swap_swap]
      exact hw
    · intro hv
      exact List.mem_map.mpr ⟨swap v, hv, swap_swap v⟩
  have hn : no ∈ vs.map swap ↔ yes ∈ vs := by simpa [swap] using h no
  have hy : yes ∈ vs.map swap ↔ no ∈ vs := by simpa [swap] using h yes
  by_cases h1 : yes ∈ vs <;> by_cases h2 : no ∈ vs <;> simp [hn, hy, h1, h2, swap]

/-- A verdict is known by whether it is `no` and whether it is `yes`. -/
theorem ext_of_iff {a b : Verdict} (h1 : a = no ↔ b = no) (h2 : a = yes ↔ b = yes) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## What a merged list says -/

/-- `yes` only when every source that adds anything is `yes`, and one does. -/
theorem all_eq_yes_iff (vs : List Verdict) :
    Verdict.all vs = yes ↔ (∀ v ∈ vs, v ≠ neutral → v = yes) ∧ ∃ v ∈ vs, v = yes := by
  rw [all_eq]
  constructor
  · intro h
    by_cases h1 : no ∈ vs
    · simp [h1] at h
    · by_cases h2 : yes ∈ vs
      · refine ⟨fun v hv hn => ?_, yes, h2, rfl⟩
        cases v
        · exact absurd rfl hn
        · rfl
        · exact absurd hv h1
      · simp [h1, h2] at h
  · rintro ⟨h1, v, hv, rfl⟩
    have hno : no ∉ vs := fun h => by simpa using h1 no h
    simp [hno, hv]

theorem all_eq_no_iff (vs : List Verdict) : Verdict.all vs = no ↔ no ∈ vs := by
  rw [all_eq]
  by_cases h1 : no ∈ vs <;> by_cases h2 : yes ∈ vs <;> simp [h1, h2]

theorem all_eq_neutral_iff (vs : List Verdict) :
    Verdict.all vs = neutral ↔ ∀ v ∈ vs, v = neutral := by
  rw [all_eq]
  constructor
  · intro h v hv
    by_cases h1 : no ∈ vs
    · simp [h1] at h
    · by_cases h2 : yes ∈ vs
      · simp [h1, h2] at h
      · cases v
        · rfl
        · exact absurd hv h2
        · exact absurd hv h1
  · intro h
    have h1 : no ∉ vs := fun hm => by simpa using h no hm
    have h2 : yes ∉ vs := fun hm => by simpa using h yes hm
    simp [h1, h2]

theorem some_eq_yes_iff (vs : List Verdict) : Verdict.some vs = yes ↔ yes ∈ vs := by
  rw [some_eq]
  by_cases h1 : yes ∈ vs <;> by_cases h2 : no ∈ vs <;> simp [h1, h2]

theorem some_eq_no_iff (vs : List Verdict) :
    Verdict.some vs = no ↔ yes ∉ vs ∧ no ∈ vs := by
  rw [some_eq]
  by_cases h1 : yes ∈ vs <;> by_cases h2 : no ∈ vs <;> simp [h1, h2]

theorem some_eq_neutral_iff (vs : List Verdict) :
    Verdict.some vs = neutral ↔ ∀ v ∈ vs, v = neutral := by
  rw [some_eq]
  constructor
  · intro h v hv
    by_cases h1 : yes ∈ vs
    · simp [h1] at h
    · by_cases h2 : no ∈ vs
      · simp [h1, h2] at h
      · cases v
        · rfl
        · exact absurd hv h1
        · exact absurd hv h2
  · intro h
    have h1 : yes ∉ vs := fun hm => by simpa using h yes hm
    have h2 : no ∉ vs := fun hm => by simpa using h no hm
    simp [h1, h2]

/-- The merge answers from which verdicts occur: not from their order, not
from how often one occurs, and a `neutral` source is not seen at all. -/
theorem all_congr {vs ws : List Verdict} (h : ∀ v, v ≠ neutral → (v ∈ vs ↔ v ∈ ws)) :
    Verdict.all vs = Verdict.all ws := by
  simp only [all_eq, h no (by decide), h yes (by decide)]

theorem some_congr {vs ws : List Verdict} (h : ∀ v, v ≠ neutral → (v ∈ vs ↔ v ∈ ws)) :
    Verdict.some vs = Verdict.some ws := by
  simp only [some_eq, h no (by decide), h yes (by decide)]

theorem all_perm {vs ws : List Verdict} (h : vs.Perm ws) : Verdict.all vs = Verdict.all ws :=
  all_congr fun _ _ => h.mem_iff

theorem all_nil : Verdict.all [] = neutral := rfl

/-- A source that adds nothing changes nothing. -/
theorem all_cons_neutral (vs : List Verdict) : Verdict.all (neutral :: vs) = Verdict.all vs :=
  all_congr fun v hv => by
    cases v <;> simp_all

theorem all_append (vs ws : List Verdict) :
    Verdict.all (vs ++ ws) = mergeAll (Verdict.all vs) (Verdict.all ws) := by
  rw [all_eq, all_eq, all_eq]
  by_cases h1 : no ∈ vs <;> by_cases h2 : yes ∈ vs <;> by_cases h3 : no ∈ ws <;>
    by_cases h4 : yes ∈ ws <;> simp [h1, h2, h3, h4, mergeAll]

/-- A group that was merged is one source: a Phi of Phis answers as the flat
list of their edges does, which is what lets a verdict kept for the inner
one be used in the outer. -/
theorem all_cons_all (vs ws : List Verdict) :
    Verdict.all (Verdict.all vs :: ws) = Verdict.all (vs ++ ws) := by
  by_cases h1 : no ∈ vs <;> by_cases h2 : yes ∈ vs <;> by_cases h3 : no ∈ ws <;>
    by_cases h4 : yes ∈ ws <;> simp_all [all_eq]

/-! ## Neutral never turns a no into a yes -/

/-- A `no` among the sources decides the answer, whatever else is there. -/
theorem all_eq_no_of_mem {vs : List Verdict} (h : no ∈ vs) : Verdict.all vs = no :=
  (all_eq_no_iff vs).mpr h

/-- More sources never lift a `no`. -/
theorem all_append_eq_no {vs : List Verdict} (ws : List Verdict) (h : Verdict.all vs = no) :
    Verdict.all (vs ++ ws) = no := by
  rw [all_eq_no_iff] at h ⊢
  exact List.mem_append_left ws h

/-- Taking a source that is not `no` for `neutral` leaves a `no` answer as it
was, and leaves a non-`no` answer non-`no`. The one way to lose a `no` is to
drop a source that is `no`. -/
theorem all_eq_no_replace {l₁ l₂ : List Verdict} {v : Verdict} (h : v ≠ no) :
    Verdict.all (l₁ ++ neutral :: l₂) = no ↔ Verdict.all (l₁ ++ v :: l₂) = no := by
  rw [all_eq_no_iff, all_eq_no_iff]
  cases v <;> simp_all

/-- The order the merge answers in: a `neutral` source adds the least, a `no`
the most. -/
def rank : Verdict → Nat
  | neutral => 0
  | yes => 1
  | no => 2

/-- Fewer sources never give a higher verdict, so a `neutral` source in place of
a missing one, or in place of a `yes`, never gives more than the sources
would. -/
theorem all_mono {vs ws : List Verdict} (h : ∀ v ∈ vs, v ∈ ws) :
    rank (Verdict.all vs) ≤ rank (Verdict.all ws) := by
  rw [all_eq, all_eq]
  by_cases h1 : no ∈ vs
  · simp [h1, h no h1]
  · by_cases h2 : yes ∈ vs
    · by_cases h3 : no ∈ ws <;> simp [h1, h2, h3, h yes h2, rank]
    · by_cases h3 : no ∈ ws <;> by_cases h4 : yes ∈ ws <;> simp [h1, h2, h3, h4, rank]

/-! ## `some` and `or` -/

theorem or_eq_some (v next : Verdict) : Verdict.or v next = Verdict.some [v, next] := by
  cases v <;> cases next <;> rfl

theorem or_comm (a b : Verdict) : Verdict.or a b = Verdict.or b a := by
  cases a <;> cases b <;> rfl

theorem or_assoc (a b c : Verdict) :
    Verdict.or (Verdict.or a b) c = Verdict.or a (Verdict.or b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem or_idem (a : Verdict) : Verdict.or a a = a := by
  cases a <;> rfl

theorem or_neutral_left (a : Verdict) : Verdict.or neutral a = a := by
  cases a <;> rfl

theorem or_neutral_right (a : Verdict) : Verdict.or a neutral = a := by
  cases a <;> rfl

theorem or_yes_left (a : Verdict) : Verdict.or yes a = yes := rfl

theorem or_yes_right (a : Verdict) : Verdict.or a yes = yes := by
  cases a <;> rfl

/-- Only `yes` counts at a terminator, so `neutral` is reported, and so is a
chain with no source at all. -/
theorem reported_iff (v : Verdict) : reported v = false ↔ v = yes := by
  cases v <;> simp [reported]

end Verdict

end ZerologLintCtx
