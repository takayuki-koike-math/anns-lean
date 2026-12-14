module

public import ANNS.ChapterI.CurrentMayerVietorisComplex

/-! # Categorical homology and the actual LF-current kernel/range quotient

The degree-zero case explicitly compares the zero outgoing differential
with the all-current cycle space. Positive degrees use the actual two
adjacent transpose maps. Thus the cube computations and long exact sequence
refer to the same cohomology groups.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory TopologicalSpace

namespace ANNS.EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

local instance instCurrentComplexCohomologyAdd (p : ℕ) : AddCommGroup (cycles (F := F) U p) :=
  (cycles (F := F) U p).addCommGroup
local instance instCurrentComplexCohomologyModule (p : ℕ) : Module ℂ (cycles (F := F) U p) :=
  (cycles (F := F) U p).module

def homologyEquiv (p : ℕ) : (complex (F := F) U).homology p ≃ₗ[ℂ] Cohomology (F := F) U p := by
  cases p with
  | zero =>
    let S : ShortComplex (ModuleCat.{max u v} ℂ) :=
      ShortComplex.moduleCatMk (differential (F := F) U 0).toLinearMap
        (0 : Current (F := F) U 0 →ₗ[ℂ] Current (F := F) U 0) (by simp)
    have eS : (complex (F := F) U).sc' 1 0 0 ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of.d])
    have e := (((complex (F := F) U).homologyIsoSc' 1 0 0
      (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    let ec : S.g.hom.ker ≃ₗ[ℂ] cycles (F := F) U 0 :=
      LinearEquiv.ofEq _ _ (LinearMap.ker_zero)
    have hr : S.moduleCatToCycles.range.map ec.toLinearMap=(boundary (F := F) U 0).range := by
      apply le_antisymm
      · rintro _ ⟨T,⟨R,rfl⟩,rfl⟩
        exact ⟨R,Subtype.ext rfl⟩
      · rintro _ ⟨R,rfl⟩
        exact ⟨S.moduleCatToCycles R,⟨R,rfl⟩,Subtype.ext rfl⟩
    exact e.trans (Submodule.Quotient.equiv _ _ ec hr)
  | succ p =>
    let S : ShortComplex (ModuleCat.{max u v} ℂ) :=
      ShortComplex.moduleCatMk (differential (F := F) U (p+1)).toLinearMap
        (differential (F := F) U p).toLinearMap (by
          apply LinearMap.ext
          exact ContinuousDualComplex.differential_square (fun k ↦ ExteriorDerivative.testD E F k U)
            (fun k ↦ ExteriorDerivative.testD_comp_testD E F k U) p)
    have eS : (complex (F := F) U).sc' (p+1+1) (p+1) p ≅ S :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
        (by simp [S,complex,HomologicalComplex.sc',HomologicalComplex.shortComplexFunctor',ChainComplex.of_d])
    have e := (((complex (F := F) U).homologyIsoSc' (p+1+1) (p+1) p
      (ChainComplex.prev ℕ (p+1)) (ChainComplex.next_nat_succ p)) ≪≫
      ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv
    exact e

end ANNS.EuclideanCurrents
