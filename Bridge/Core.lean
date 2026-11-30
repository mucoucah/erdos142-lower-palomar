module

public import OAI.Combinatorics.Progressions.Model
public import OAI.Combinatorics.Progressions.Results.Conclusions

@[expose] public section

/-
Statement-independent bridge lemmas (written for Thiago Campos's Math Research work, 2026-11-28).
They depend only on OpenAI's openai/math Progressions development (OpenAI, "Quasipolynomial
Bounds for Arithmetic Progressions", Apache-2.0), not on any copy of the formal-conjectures
definitions, so `Solution.lean` can import them next to its own verbatim copy of the statement.
Author/maintainer: Thiago Campos, ORCID https://orcid.org/0009-0002-7393-953X.
-/
open Asymptotics Filter Real

namespace Astra142

/-- An OAI-style AP of length `k` contains one of any shorter length. -/
lemma hasAP_mono {A : Set ℕ} {k k' : ℕ} (hkk : k' ≤ k) (h : OAI.Erdos3.HasAP A k) :
    OAI.Erdos3.HasAP A k' := by
  obtain ⟨a, d, hd, h⟩ := h
  exact ⟨a, d, hd, fun i hi => h i (by omega)⟩

lemma extremalNumber_anti {k k' : ℕ} (hkk : k' ≤ k) (N : ℕ) :
    OAI.Erdos3.extremalNumber k' N ≤ OAI.Erdos3.extremalNumber k N := by
  classical
  unfold OAI.Erdos3.extremalNumber
  apply Finset.sup_mono
  intro S hS
  simp only [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, fun h => hS.2 (hasAP_mono hkk h)⟩

/-- OpenAI's bound for every `k > 1` (for `k = 2` via the `k = 3` bound). -/
lemma quantitativeDensityBound_of_one_lt {k : ℕ} (hk : 1 < k) :
    OAI.Erdos3.QuantitativeDensityBound k := by
  obtain ⟨C, c, η, hC, hc, hη, hbd⟩ :=
    OAI.Erdos3.manuscriptQuantitativeDensityTheorem (max k 3) (le_max_right _ _)
  refine ⟨C, c, η, hC, hc, hη, fun N hN => ?_⟩
  have h := extremalNumber_anti (le_max_left k 3) N
  exact (by exact_mod_cast h : (OAI.Erdos3.extremalNumber k N : ℝ) ≤ _).trans (hbd N hN)


/-- `x - c x^(1+η) → -∞`. -/
lemma tendsto_sub_rpow {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun x : ℝ => x - c * x ^ (1 + η)) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => x ^ η) atTop atTop := tendsto_rpow_atTop hη
  have hev : ∀ᶠ x : ℝ in atTop, x - c * x ^ (1 + η) ≤ -x := by
    filter_upwards [h1.eventually_ge_atTop (2 / c), eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [rpow_add' hx0 (by linarith), rpow_one]
    have : 2 ≤ c * x ^ η := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp
        _ ≤ c * x ^ η := by gcongr
    nlinarith
  exact tendsto_atBot_mono' atTop hev tendsto_neg_atTop_atBot

/-- `log N · exp(-c (log log N)^(1+η)) → 0`. -/
lemma tendsto_log_mul_exp {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto (fun N : ℕ => Real.log N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)))
      atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmain : Tendsto (fun N : ℕ => Real.exp (Real.log (Real.log N) -
      c * (Real.log (Real.log N)) ^ (1 + η))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp ((tendsto_sub_rpow hc hη).comp hL)
  refine hmain.congr' ?_
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [hpos] with N hN
  simp only [sub_eq_add_neg, Real.exp_add, Real.exp_log hN, neg_mul]

/-- The same little-o, stated for any function `r` that is bounded by
OpenAI's `extremalNumber`. Used by `Solution.lean` so the compared
declaration can use the Challenge/Solution copy of `r`. -/
theorem littleO_of_bound {k : ℕ} (r : ℕ → ℕ → ℕ)
    (hle : ∀ N, r k N ≤ OAI.Erdos3.extremalNumber k N)
    (hB : OAI.Erdos3.QuantitativeDensityBound k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨C, c, η, hC, hc, hη, hbd⟩ := hB
  set g : ℕ → ℝ := fun N => C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))
  have h1 : (fun N => (r k N : ℝ)) =O[atTop] g := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hr : (r k N : ℝ) ≤ OAI.Erdos3.extremalNumber k N := by exact_mod_cast hle N
    have hg : 0 ≤ g N := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hg, one_mul]
    exact hr.trans (hbd N hN)
  have h2 : g =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    have hlogpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    rw [isLittleO_iff_tendsto']
    · have := (tendsto_log_mul_exp hc hη).const_mul C
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hlogpos, eventually_ge_atTop 1] with N hN hN1
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      simp only [g]
      field_simp
    · filter_upwards [hlogpos, eventually_ge_atTop 1] with N hN hN1 h0
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      exact absurd h0 (div_ne_zero hNpos.ne' hN.ne')
  exact h1.trans_isLittleO h2

end Astra142
