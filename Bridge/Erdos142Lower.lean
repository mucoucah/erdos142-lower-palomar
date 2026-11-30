module

public import Bridge.Analytic
public import OAI.Combinatorics.Progressions.Results.Conclusions

@[expose] public section

/-
CREDIT: The analytic heart of this proof is OpenAI's theorem
  `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`
from openai/math, "Quasipolynomial Bounds for Arithmetic Progressions" (OpenAI, 2026),
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean
license Apache-2.0. Used unmodified.
The statement is formal-conjectures' `Erdos142.erdos_142.variants.lower`
(google-deepmind/formal-conjectures, Apache-2.0).
Bridge lemmas: written for Thiago Campos's Math Research work, 2026-11-28.
Author/maintainer: Thiago Campos, ORCID https://orcid.org/0009-0002-7393-953X.
-/
open Asymptotics Filter


namespace Erdos142

/-- formal-conjectures `erdos_142.variants.lower`, exact statement. -/
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  Astra142.littleO_of_quantitativeDensityBound hk (Astra142.quantitativeDensityBound_of_one_lt hk)

/-- The k ≥ 4 case requested. -/
theorem erdos_142.variants.lower_four_le (k : ℕ) (hk : 4 ≤ k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  erdos_142.variants.lower k (by omega)

end Erdos142

