module

public import ANNS.ChapterI.OpenDeRhamCohomology
public import Mathlib.Algebra.Homology.HomologySequence

/-! # Comparing categorical homology with the actual ordinary form quotient -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory TopologicalSpace

namespace ANNS.OpenDeRham

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

def homologyEquiv (p : ℕ) : (complex (F := F) U).homology p ≃ₗ[ℂ]
    Cohomology (F := F) U p := by
  cases p with
  | zero =>
    let S : ShortComplex (ModuleCat.{max u v} ℂ) :=
      ShortComplex.moduleCatMk (0 : Space (F := F) U 0 →ₗ[ℂ] Space (F := F) U 0)
        (d U 0) (by simp)
    have eS : (complex (F := F) U).sc' 0 0 1 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',
          CochainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',
          CochainComplex.of.d])
    have e := (((complex (F := F) U).homologyIsoSc' 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    have hz : S.moduleCatToCycles=0 := by ext x; rfl
    have hr : S.moduleCatToCycles.range=boundaries (F := F) U 0 := by
      rw [hz,LinearMap.range_zero]
      rfl
    exact e.trans (Submodule.quotEquivOfEq _ _ hr)
  | succ p =>
    let S : ShortComplex (ModuleCat.{max u v} ℂ) :=
      ShortComplex.moduleCatMk (d (F := F) U p) (d U (p+1)) (by
        apply LinearMap.ext
        exact OpenEuclideanForms.d_square U)
    have eS : (complex (F := F) U).sc' p (p+1) (p+1+1) ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',
          CochainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',
          CochainComplex.of_d])
    have e := (((complex (F := F) U).homologyIsoSc' p (p+1) (p+1+1)
      (CochainComplex.prev_nat_succ p) (CochainComplex.next ℕ (p+1))) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    exact e

end ANNS.OpenDeRham
