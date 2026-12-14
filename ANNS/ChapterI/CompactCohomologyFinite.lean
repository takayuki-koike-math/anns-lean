module

public import ANNS.ChapterI.Schwartz
public import ANNS.ChapterI.CompactCohomology

/-! # ANNS I.6.57(ii): compact comparison and finite-dimensional cohomology

Following Appendix p. 837, apply Schwartz's theorem to (-r,b) and
the compact map (x,y) ↦ r(x). The quotient is the actual quotient
of cycles by boundaries, with its quotient topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.CompactCohomology

variable {A E F : Type*}
variable [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
variable [PolynormableSpace ℂ A] [CompleteSpace A] [FirstCountableTopology A]
variable [Module ℝ A] [IsScalarTower ℝ ℂ A] [ContinuousSMul ℝ A]
variable [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
variable [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [PolynormableSpace ℂ F] [CompleteSpace F] [FirstCountableTopology F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F] [T2Space F]
variable (r : E →L[ℂ] F) (S : Submodule ℂ E) (b : A →L[ℂ] F)
variable (h : S ≤ b.range.comap r.toLinearMap)

/-- I.6.57(ii): a compact surjective comparison on cohomology forces finite dimension
and the Hausdorff property. The final component also records closedness of boundaries. -/
theorem finiteDimensional_hausdorff (hsurj : Surjective (inducedMap r S b h))
    (hr : IsCompactOperator r) :
    FiniteDimensional ℂ (F ⧸ b.range) ∧ T2Space (F ⧸ b.range) ∧
      IsClosed (b.range : Set F) := by
  have hk : IsCompactOperator (perturbation (A := A) r) :=
    hr.comp_clm (ContinuousLinearMap.fst ℂ E A)
  have hs := CompactPerturbation.schwartz (transfer r b) (perturbation (A := A) r)
    (transfer_surjective r S b h hsurj) hk
  rwa [transfer_add_perturbation_range] at hs

end ANNS.CompactCohomology
