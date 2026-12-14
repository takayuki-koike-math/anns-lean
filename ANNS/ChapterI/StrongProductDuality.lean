module

public import ANNS.ChapterI.StrongDualSeparate

/-! # I.8.49–53. A full duality in the strong topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {Z E H : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [ContinuousSMul ℂ Z] [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (π : E →ₗ[ℂ] H) (hπ : IsQuotientMap π) (e : H ≃ₗ[ℂ] Module.Dual ℂ Z)
    (he : ∀ z, Continuous fun x ↦ e (π x) z) (hc : ∀ x, Continuous (e x))

omit [T2Space E] in
include hπ he in
theorem continuous_inverse : Continuous (upgrade e hc).symm := by
  let b := Module.Free.chooseBasis ℂ Z
  let := basis_countable π hπ.surjective e he b
  let f := coordinates π e he b
  have hf : Surjective f := coordinates_surjective π hπ.surjective e he b
  have ho : IsOpenMap f := FrechetOpen.isOpenMap_frechet (f.restrictScalars ℝ) hf
  let S := e.symm ∘ (b.constr ℂ (M' := ℂ))
  have hS : Continuous S := by
    apply (ho.isQuotientMap f.continuous hf).continuous_iff.mpr
    refine hπ.continuous.congr fun x ↦ ?_
    change π x = e.symm (b.constr ℂ ((b.constr ℂ).symm (e (π x))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  have ha : Continuous fun g : StrongDual ℂ Z ↦ (b.constr ℂ).symm g.toLinearMap :=
    continuous_pi fun i ↦ (ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (b i)).continuous
  refine (hS.comp ha).congr fun g ↦ ?_
  change e.symm (b.constr ℂ ((b.constr ℂ).symm g.toLinearMap)) = e.symm g.toLinearMap
  rw [LinearEquiv.apply_symm_apply]

/-- In the given quotient topology the full algebraic pairing induces an
isomorphism onto the strong dual, including for infinite-dimensional H. -/
def strongEquiv : H ≃L[ℂ] StrongDual ℂ Z where
  __ := upgrade e hc
  continuous_toFun := hπ.continuous_iff.mpr
    (strong_of_separate ((upgrade e hc).toLinearMap.comp π) he)
  continuous_invFun := continuous_inverse π hπ e he hc

theorem strongEquiv_apply (x : H) (z : Z) :
    strongEquiv π hπ e he hc x z = e x z := rfl

end ANNS.FullTestDuality
