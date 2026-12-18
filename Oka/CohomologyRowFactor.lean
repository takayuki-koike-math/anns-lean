module

public import Oka.CohomologyRowMatrix
public import Oka.FibreCohomologyHomology

/-! The rank on homology is the rank of the map from cycles to opcycles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open scoped ENat
variable {A B C D E F : ModuleCat.{0} ℂ}
variable {S T : ShortComplex (ModuleCat.{0} ℂ)}

abbrev dimImage (u : A ⟶ B) := Module.finrank ℂ (LinearMap.range u.hom)

theorem epi_first (v : A ⟶ B) [Epi v] (w : B ⟶ C) :
    dimImage (v ≫ w) = dimImage w := by
  have a : Function.Surjective v.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  rw [dimImage,ModuleCat.hom_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr a)]

theorem mono_last (v : A ⟶ B) (w : B ⟶ C) [Mono w] :
    dimImage (v ≫ w) = dimImage v := by
  have a : Function.Injective w.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [dimImage,ModuleCat.hom_comp,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective w.hom a _).symm.finrank_eq

theorem cycles (S : ShortComplex (ModuleCat.{0} ℂ)) :
    LinearMap.ker S.g.hom = LinearMap.range S.iCycles.hom := by
  let A := ShortComplex.mk S.iCycles S.g S.iCycles_g
  have e : A.Exact := A.exact_of_f_is_kernel S.leftHomologyData.hi
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker A).mp e).symm

theorem opcycles (S : ShortComplex (ModuleCat.{0} ℂ)) :
    LinearMap.ker S.pOpcycles.hom = LinearMap.range S.f.hom := by
  let A := ShortComplex.mk S.f S.pOpcycles S.f_pOpcycles
  have e : A.Exact := A.exact_of_g_is_cokernel S.rightHomologyData.hp
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker A).mp e).symm

theorem factor (v : S ⟶ T) :
    dimImage ((S.iCycles ≫ v.τ₂) ≫ T.pOpcycles) =
      dimImage (ShortComplex.homologyMap v) := by
  rw [← ShortComplex.cyclesMap_i v,Category.assoc,← T.homology_π_ι,← Category.assoc,
    ← ShortComplex.homologyπ_naturality,mono_last,epi_first]
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
