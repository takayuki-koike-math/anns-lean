module

public import Oka.CohomologyRowFactor
public import Oka.ResidueRankLinear

/-! Finite homology and a test for isomorphisms in terms of both dimensions and rank. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 127000
open scoped ENat
variable {A B C D E F : ModuleCat.{0} ℂ}
variable {S T : ShortComplex (ModuleCat.{0} ℂ)}

theorem finite_homology (S : ShortComplex (ModuleCat.{0} ℂ)) [FiniteDimensional ℂ ↥S.X₂] :
    FiniteDimensional ℂ ↥S.homology := by
  have : FiniteDimensional ℂ ↥S.moduleCatLeftHomologyData.H := by
    change FiniteDimensional ℂ (↥(LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.symm.finiteDimensional

theorem isIso_test (v : A ⟶ B) [FiniteDimensional ℂ ↥A] [FiniteDimensional ℂ ↥B] :
    IsIso v ↔ dimImage v = Module.finrank ℂ ↥A ∧ dimImage v = Module.finrank ℂ ↥B := by
  constructor
  · intro h
    have e : Function.Surjective v.hom := (ModuleCat.epi_iff_surjective v).mp inferInstance
    refine ⟨LinearMap.finrank_range_of_inj
      (show Function.Injective v.hom from (ModuleCat.mono_iff_injective v).mp inferInstance),?_⟩
    rw [dimImage,LinearMap.range_eq_top.mpr e,finrank_top]
  · rintro ⟨h,l⟩
    have : Mono v := by
      apply (ModuleCat.mono_iff_injective v).mpr
      apply (AnalyticSpace.ResidueRank.injective_test v.hom).mpr
      have e := (LinearMap.finrank_range_add_finrank_ker v.hom).trans h.symm
      exact Nat.add_left_cancel (e.trans (Nat.add_zero _).symm)
    have : Epi v := (ModuleCat.epi_iff_surjective v).mpr
      (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq l))
    exact isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
