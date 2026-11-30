module

public import Mathlib

@[expose] public section

/-!
# Erdős problem 142, lower variant

This Challenge is the small statement a mathematical reader should audit.
It uses only Lean core and Mathlib. It records the formal-conjectures
statement of `Erdos142.erdos_142.variants.lower`:

`r_k(N) = o_k(N / log N)` for every integer `k > 1`,

where `r_k(N)` is the largest size of a subset of `{1, …, N}` with no
non-trivial `k`-term arithmetic progression.

The arithmetic-progression definitions and the abbreviation `r` are
vendored from google-deepmind/formal-conjectures (Apache-2.0, Copyright
2025 The Formal Conjectures Authors):

- `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
  (`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`,
  `Set.IsAPOfLengthFree.maxCard`)
- `FormalConjectures/ErdosProblems/142.lean` (`Erdos142.r` and the
  statement of `variants.lower`)

at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (2026-11-24). The
compared theorem type is unchanged on later `main`.

This file states the claim only. The proof is supplied by `Solution.lean`.
This is the lower variant, not an asymptotic formula for `r_k(N)`.
-/

open Asymptotics Filter

variable {α : Type*} [AddCommMonoid α]

/-- `s` is a (possibly trivial) arithmetic progression of length `l`
with first term `a` and common difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is a (possibly trivial) arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- `s` contains no arithmetic progression of length `l`, other than
progressions of length at most one. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/-- Largest cardinality of a subset of `{1, …, N}` with no arithmetic
progression of length `k`. -/
noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

namespace Erdos142

/-- formal-conjectures abbreviation for `r_k(N)`. -/
noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

/--
Show that `r_k(N) = o_k(N / log N)`, where `r_k(N)` is the largest
possible size of a subset of `{1, …, N}` that does not contain any
non-trivial `k`-term arithmetic progression.
-/
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry

end Erdos142
