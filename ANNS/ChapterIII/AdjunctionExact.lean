module

public import ANNS.ChapterIII.AdjunctionOnto

/-! # ANNS III.2.145 and Exercise III.3(i). Exactness of the holomorphic tangent and normal sequence on each fiber -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

variable {a F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

include b c in
theorem ontoLine_surjective (y : Y) : Surjective (ontoLine a F L s y) := by
  apply surjective_of_ne_zero_of_finrank_eq_one (L.data.rank (F y))
  intro hz
  have h := ontoLine_coord c (window_mem a b F L y)
    ((TA a).data.write (F y) (F y) (axis c y))
  rw [hz,LinearMap.zero_apply,map_zero,(TA a).data.read_write (i:=F y) (a.mem _)] at h
  exact (exists_axis c y).choose_spec h.symm

include c in
theorem annihilates_inclusion (y : Y) (v : (TA b).V y) :
    ontoLine a F L s y (inclusionMap a b F y v) = 0 := by
  have h := annihilates c (window_mem a b F L y) ((TA b).data.read y y v)
  rw [← inclusion_coord a b F c.immersion.regular (b.mem _) (a.mem _)] at h
  change conormal a F L s y y _ • L.data.write _ _ (Pi.single 0 1) = 0
  rw [h,zero_smul]

include c in
theorem kernel (y : Y) :
    LinearMap.range (inclusionMap a b F y) = LinearMap.ker (ontoLine a F L s y) := by
  let _ := (TA a).data.finiteDimensional (F y)
  let _ := (TA b).data.finiteDimensional y
  let _ := L.data.finiteDimensional (F y)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,rfl⟩
    exact annihilates_inclusion b c y v
  rw [LinearMap.finrank_range_of_inj (inclusion_injective a b F c.immersion y),(TA b).data.rank]
  have he := (ontoLine a F L s y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (ontoLine_surjective b c y),finrank_top,L.data.rank,
    (TA a).data.rank] at he
  omega

include c in
theorem exact_fibers (y : Y) :
    Injective (inclusionMap a b F y) ∧
      Function.Exact (inclusionMap a b F y) (ontoLine a F L s y) ∧
      Surjective (ontoLine a F L s y) := by
  refine ⟨inclusion_injective a b F c.immersion y,?_,ontoLine_surjective b c y⟩
  intro v
  change v ∈ LinearMap.ker (ontoLine a F L s y) ↔ v ∈ LinearMap.range (inclusionMap a b F y)
  rw [kernel b c]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction