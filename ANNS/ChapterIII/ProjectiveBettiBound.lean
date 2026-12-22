module

public import ANNS.ChapterIII.ProjectiveHomologyStep
public import ANNS.ChapterI.SingularCohomologyScalars

/-! # ANNS III.2.128. Dualizing a surjection in integral homology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open CategoryTheory

def pull (f : IntegralSingularHomology X k ⟶ IntegralSingularHomology Y k) :
    (IntegralSingularHomology Y k →ₗ[ℤ] ℂ) →ₗ[ℂ] (IntegralSingularHomology X k →ₗ[ℤ] ℂ) where
  toFun v := v.comp f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem betti_le_of_epi [FiniteDimensional ℂ (SingularCohomology X ℂ k)]
    (f : IntegralSingularHomology X k ⟶ IntegralSingularHomology Y k) (hf : Epi f) :
    Module.finrank ℂ (SingularCohomology Y ℂ k) ≤ Module.finrank ℂ (SingularCohomology X ℂ k) := by
  have hi : Injective (pull f) := by
    intro u v h
    ext y
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective f).mp hf y
    exact DFunLike.congr_fun h x
  let a := singularCohomologyComplexEquiv X ℂ k
  let b := singularCohomologyComplexEquiv Y ℂ k
  let T := (a.symm.toLinearMap.comp (pull f)).comp b.toLinearMap
  exact LinearMap.finrank_le_finrank_of_injective (f := T)
    ((a.symm.injective.comp hi).comp b.injective)

end ANNS.ChapterIII.ProjectiveTopology
