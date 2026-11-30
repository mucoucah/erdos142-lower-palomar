module

public import Bridge.Core

@[expose] public section

/-!
# Proved solution

Comparator checks that `Erdos142.erdos_142.variants.lower` here has exactly
the same statement as in `Challenge.lean` and uses only the permitted
axioms `propext`, `Quot.sound`, and `Classical.choice`.

The proof applies OpenAI's `manuscriptQuantitativeDensityTheorem`
(openai/math, Apache-2.0) through the bridge lemmas in `Bridge`.

This is a proof of the lower variant `r_k(N) = o(N / log N)`, not of an
asymptotic formula for `r_k(N)`.

Author/maintainer: Thiago Campos, ORCID https://orcid.org/0009-0002-7393-953X.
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

lemma oai_apFree_of_fc {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) :
    OAI.Erdos3.APFree A k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)

lemma r_le_extremalNumber {k : ℕ} (hk : 1 < k) (N : ℕ) :
    r k N ≤ OAI.Erdos3.extremalNumber k N := by
  classical
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · exact ⟨0, ∅, by simp, fun t ht _ => by
      have : t = ∅ := Set.eq_empty_of_subset_empty (by simpa using ht)
      subst this
      exact absurd ‹_› (by
        rintro ⟨a, d, hc, -⟩
        have h0 : (k : ℕ∞) = 0 := by rw [← hc]; simp
        have : k = 0 := by exact_mod_cast h0
        omega), rfl⟩
  · rintro m ⟨S, hS, hfree, rfl⟩
    unfold OAI.Erdos3.extremalNumber
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, oai_apFree_of_fc hk hfree⟩)

/-- formal-conjectures `erdos_142.variants.lower`, exact statement. -/
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  Astra142.littleO_of_bound r (fun N => r_le_extremalNumber hk N)
    (Astra142.quantitativeDensityBound_of_one_lt hk)

end Erdos142
