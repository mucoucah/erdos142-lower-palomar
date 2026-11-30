module

public import Mathlib

@[expose] public section

/-!
Vendored copy of the definitions needed to STATE formal-conjectures'
`erdos_142.variants.lower`.

Source (Apache-2.0, Copyright 2025 The Formal Conjectures Authors):
  https://github.com/google-deepmind/formal-conjectures
  - FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean
  - FormalConjectures/ErdosProblems/142.lean
  at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 (2026-11-24).
-/

open Asymptotics Filter

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

noncomputable def Set.IsAPOfLengthFree.maxCard (k : ℕ) (N : ℕ) : ℕ :=
  sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

namespace Erdos142

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

end Erdos142
