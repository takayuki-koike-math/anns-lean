module

public import ANNS.ChapterIII.IndexScalarMaps

/-! # ANNS III.2, (197). Euler characteristic across a quotient supported at one point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII
set_option backward.defeqAttrib.useBackward true
namespace Scalar
variable {S : Type} [Ring S] (c : ℂ →+* S)
    {A B C D E : ModuleCat.{0} S}

theorem euler {f : A ⟶ B} {g : B ⟶ C} {i : C ⟶ D} {j : D ⟶ E}
    (hf : Mono f) (hfg : ExactPair f g) (hgi : ExactPair g i) (hij : ExactPair i j)
    (hj : Epi j) (hb : finite c B) (hc : finite c C) (hd : finite c D) :
    (dim c B : ℤ) - dim c E = ((dim c A : ℤ) - dim c D) + dim c C := by
  let _ := scalars c A
  let _ := scalars c B
  let _ := scalars c C
  let _ := scalars c D
  let _ := scalars c E
  let _ : FiniteDimensional ℂ B := hb
  let _ : FiniteDimensional ℂ C := hc
  let _ : FiniteDimensional ℂ D := hd
  have hg := (convert c g).finrank_range_add_finrank_ker
  have hi := (convert c i).finrank_range_add_finrank_ker
  have h := (convert c j).finrank_range_add_finrank_ker
  have hinj : Function.Injective (convert c f) := (ModuleCat.mono_iff_injective f).mp hf
  have hsur : Function.Surjective (convert c j) := (ModuleCat.epi_iff_surjective j).mp hj
  rw [← exact c hfg,LinearMap.finrank_range_of_inj hinj] at hg
  rw [← exact c hgi] at hi
  rw [← exact c hij,LinearMap.range_eq_top.mpr hsur,finrank_top] at h
  change (Module.finrank ℂ B : ℤ) - Module.finrank ℂ E =
    ((Module.finrank ℂ A : ℤ) - Module.finrank ℂ D) + Module.finrank ℂ C
  omega

end Scalar

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex