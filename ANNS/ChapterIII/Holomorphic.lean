module

public import ANNS.Foundations

/-!
# Analytic functions: the available part of ANNS III.1.18

The one-variable holomorphic/analytic equivalence is complete. In several variables we
export the analytic-to-smooth direction and the identity principle for analytic functions.
The distributional `dbar` equivalence in III.1.18(iv) is NOT formalized here.
-/

@[expose] public section

open Set Filter Topology

namespace ANNS.ChapterIII

/-- ANNS III.1.18(i) iff (ii), in one complex variable, using mathlib's power-series
definition of analyticity. The full several-variable and distributional statement is pending. -/
theorem theorem_1_18_one_variable {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} :
    DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  (Complex.analyticOnNhd_iff_differentiableOn hU).symm

/-- ANNS III.1.18(ii), the smoothness part of (iii), for a domain in `ℂⁿ`.
`AnalyticOnNhd` uses continuous multilinear power series; the coordinate-series comparison
and the `dbar` clause are not asserted by this theorem. -/
theorem theorem_1_18_analytic_smooth {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  exact (hf.contDiffOn hU.uniqueDiffOn).restrict_scalars ℝ

/-- The analytic identity principle used in ANNS III §1.2, formulated in any finite dimension.
Agreement near one point of a connected domain implies agreement throughout the domain. -/
theorem identity_principle {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsConnected U) {f g : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {z : Fin n → ℂ} (hz : z ∈ U) (hfg : f =ᶠ[𝓝 z] g) : EqOn f g U :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg hU.isPreconnected hz hfg

/-- Maximum-modulus boundary estimate used in ANNS III §1.2. This works in several variables.
`DiffContOnCl` records holomorphicity in the domain and continuity on its closure. -/
theorem maximum_modulus_boundary {n : ℕ} [Nonempty (Fin n)]
    {U : Set (Fin n → ℂ)} (hU : Bornology.IsBounded U)
    {f : (Fin n → ℂ) → ℂ} (hf : DiffContOnCl ℂ f U)
    {M : ℝ} (hM : ∀ z ∈ frontier U, ‖f z‖ ≤ M)
    {z : Fin n → ℂ} (hz : z ∈ closure U) : ‖f z‖ ≤ M :=
  Complex.norm_le_of_forall_mem_frontier_norm_le hU hf hM hz

end ANNS.ChapterIII
