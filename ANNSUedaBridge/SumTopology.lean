module

public import ANNSUedaBridge.ConvexSum

/-! # ANNS IV.1.28. The universal property for complex-linear maps. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

scoped instance smul_sum : ContinuousSMul ℂ A.SumSpace := by
  constructor
  have hc := ((Complex.continuous_re.comp continuous_fst).smul
    (continuous_snd : Continuous (Prod.snd : ℂ × A.SumSpace → A.SumSpace))).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((A.continuous_scalar Complex.I).comp continuous_snd))
  apply hc.congr
  intro p
  change p.1.re • p.2 + p.1.im • (Complex.I • p.2) = p.1 • p.2
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

theorem final_sum {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (f : A.SumSpace →ₗ[ℂ] F) :
    Continuous f ↔ ∀ i,Continuous (f.comp (A.single i)) := by
  let _ := (PolynormableSpace.withSeminorms ℂ F).isTopologicalAddGroup
  let _ := Module.restrictScalars ℝ ℂ F
  let _ : IsScalarTower ℝ ℂ F := IsScalarTower.restrictScalars ℝ ℂ F
  let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ F :=
    (PolynormableSpace.withSeminorms ℂ F).toLocallyConvexSpace
  exact ANNS.LocallyConvexFinal.continuous_iff A.injReal (f.restrictScalars ℝ)

end Sequence

end
end ANNS.ChapterIV.JetTopology
