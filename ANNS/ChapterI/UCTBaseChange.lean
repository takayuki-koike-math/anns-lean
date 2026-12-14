module

public import ANNS.ChapterI.UCTSingular
public import ANNS.ChapterI.UCTTensor

/-! # ANNS Mini-Exercise I.7.22(ii) — tensoring integral cohomology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u v w

namespace ANNS.AlgebraicTopology

open UniversalCoefficients ChainCohomology
variable (X : Type) [TopologicalSpace X]

private theorem annihilator {A : Type} [AddCommGroup A] [Module ℤ A]
    (a : Submodule.torsion ℤ A) :
    ∃ n : ↥(nonZeroDivisors ℤ), (n : ℤ) • a = 0 := by
  obtain ⟨n,h⟩ := a.property
  refine ⟨n,?_⟩
  apply (Submodule.torsion ℤ A).subtype_injective
  rw [map_zsmul,map_zero,← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]
  exact h

theorem eval_kernel_torsion (q : ℕ)
    (hf : ∀ i, i + 1 = q → Module.Finite ℤ (IntegralSingularHomology X i)) :
    (evalSingular X ℤ q).ker ≤ Submodule.torsion ℤ (SingularCohomology X ℤ q) := by
  cases q with
  | zero =>
    rw [LinearMap.ker_eq_bot.mpr (universal_coefficients_zero X ℤ).1]
    exact bot_le
  | succ q =>
    let := hf q rfl
    obtain ⟨e⟩ := ChapterI.miniExercise_5_6_pid ℤ (IntegralSingularHomology X q)
    rw [← (universal_coefficients X ℤ q).2.1]
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := annihilator (e x)
    have hx : (n : ℤ) • x = 0 := e.injective (by rw [map_zsmul,hn,map_zero])
    exact ⟨n,show (n : ℤ) • extInclusion X ℤ q x = 0 by rw [← map_zsmul,hx,map_zero]⟩

variable (G : Type*) [AddCommGroup G] [DivisibleBy G ℤ] [Module.IsTorsionFree ℤ G]

def baseChange (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)]
    (hf : ∀ i, i + 1 = q → Module.Finite ℤ (IntegralSingularHomology X i)) :
    SingularCohomology X ℤ q ⊗[ℤ] G ≃ₗ[ℤ] SingularCohomology X G q :=
  (LinearEquiv.ofBijective ((evalSingular X ℤ q).rTensor G)
    (rTensor_bijective G _ (evalSurjective X ℤ q) (eval_kernel_torsion X q hf))).trans
      (singularCohomologyDualTensorEquiv X G q).symm

/-- ANNS (23), Appendix p.842, in particular for ℝ and ℂ. -/
def mini_exercise_7_22_ii (q : ℕ) [hf : ∀ i, Module.Finite ℤ (IntegralSingularHomology X i)] :
    SingularCohomology X ℤ q ⊗[ℤ] G ≃ₗ[ℤ] SingularCohomology X G q :=
  baseChange X G q (fun i _ ↦ hf i)

end ANNS.AlgebraicTopology
