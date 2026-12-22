module

public import ANNS.ChapterIII.AdjunctionExact

/-! # ANNS III.2.145 and Exercise III.3(i). The quotient of the ambient tangent fibers is the restricted holomorphic line -/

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

abbrev normalFiber (y : Y) :=
  (TA a).V (F y) ⧸ LinearMap.range (inclusionMap a b F y)

abbrev project (y : Y) : (TA a).V (F y) →ₗ[ℂ] normalFiber a b F y :=
  (LinearMap.range (inclusionMap a b F y)).mkQ

variable {a F L s} (c : RegularZero (B:=B) a F L s)

def quotientIso (y : Y) : normalFiber a b F y ≃ₗ[ℂ] (backLine c L).V y :=
  (Submodule.quotEquivOfEq _ _ (kernel b c y)).trans
    ((ontoLine a F L s y).quotKerEquivOfSurjective (ontoLine_surjective b c y))

theorem quotientIso_apply (y : Y) (v : (TA a).V (F y)) :
    quotientIso b c y (project a b F y v) = ontoLine a F L s y v := rfl

def normal : HolBundle.Object B 1 :=
  ((backLine c L).data.transport (quotientIso (L:=L) (F:=F) b c)).object

def normalIso : (normal b c).data.Iso (backLine c L).data :=
  (backLine c L).data.transportIso (quotientIso (L:=L) (F:=F) b c)

theorem normal_class :
    Line.cl (normal b c) = Intersection.restrictLine (morphism c.immersion.regular) (Line.cl L) := by
  rw [pull_class]
  exact (Line.eq_iff _ _).mpr ⟨normalIso b c⟩

theorem project_holomorphic :
    ((TA a).data.pullObject c.immersion.regular).data.IsMap (normal b c).data
      (project a b F) := by
  apply (((TA a).data.pullObject c.immersion.regular).data.map_iff (normal b c).data).mpr
  apply BundleSections.compatible_of_good
  intro v y hv
  apply ((backLine c L).data.transport_good (quotientIso (L:=L) (F:=F) b c)).mpr
  exact ((ontoLine_holomorphic c b) ⟨y,v y⟩).comp
    (F:=fun z => (⟨z,v z⟩ : Bundle.TotalSpace (H 2) ((TA a).data.pullObject c.immersion.regular).V)) hv

theorem exercise_3_i :
    HolBundle.Isomorphic (Tangent.canonical b)
      (Line.tensor (backLine c (Tangent.canonical a)) (normal b c)) := by
  apply (Line.eq_iff _ _).mp
  rw [Line.tensor_class,normal_class,pull_class]
  exact adjunction_class b c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction