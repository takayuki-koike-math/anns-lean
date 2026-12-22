module

public import ANNS.ChapterIII.PerezContactLimit
public import ANNSUedaBridge.PerezBoundaryContact

/-! # ANNS III.3.18. The invariant compactum theorem -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

variable {f : OpenPartialHomeomorph ℂ ℂ} {U : Set ℂ} {θ : ℝ}

/-- Quadratic approximations with their parametrizations and the unfilled Hausdorff limit. -/
theorem disc_limit
    (a : Admissible f U) (d : deriv f 0 = multiplier θ) :
    ∃ (β : ℕ → ℝ) (φ : ℕ → ℂ → ℂ) (R : ℕ → ℝ) (A : ℕ → NonemptyCompacts ℂ)
      (L : NonemptyCompacts ℂ), Tendsto β atTop (𝓝 θ) ∧
      (∀ i, QuadraticDisc (rotated f θ (β i)) (β i) U (φ i) (R i) (A i)) ∧
      Tendsto A atTop (𝓝 L) ∧ SiegelCompactum f (fill L) ∧
      fill L ⊆ closure U ∧ (fill L ∩ frontier U).Nonempty :=
  disc_limit_of_comparison265 comparison_265 a d

/-- III.3.18. At every real angle there is a full invariant compact connected set meeting the boundary of the admissible domain. -/
theorem theorem_3_18
    (a : Admissible f U) (d : deriv f 0 = multiplier θ) :
    ∃ K, SiegelCompactum f K ∧ (0 : ℂ) ∈ K ∧ K ⊆ closure U ∧
      (K ∩ frontier U).Nonempty ∧ f '' K = K ∧ f.symm '' K = K :=
  theorem_3_18_of_comparison265 comparison_265 a d

end ANNS.ChapterIII.Dynamics.Perez
