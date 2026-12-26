module

public import ANNSUedaBridge.CenterAdjunctionFactor

/-! # ANNS IV.1.14. The whole-space inclusion and the functor of reduced centers -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

open RedCpxSp
variable {X Y : RedCpxSp} {A B C : ANM} {R S T : LocRingSpC}

/-- The map on the model marked by zero is the given global map. -/
def wholeMap (f : X ⟶ Y) : whole X ⟶ whole Y :=
  fromWhole (X:=X) (A:=whole Y) f.hom.hom (zero_vanishes _)

theorem evaluate_wholeMap (f : X ⟶ Y) : evaluate (wholeMap f) = f.hom.hom :=
  evaluate_fromWhole _ _

/-- The functor E of IV.1.14. -/
def E : RedCpxSp ⥤ ANM where
  obj := whole
  map := wholeMap
  map_id X := evaluate_injective X _ ((evaluate_wholeMap (𝟙 X)).trans (evaluate_id X).symm)
  map_comp {X Y Z} f g := by
    apply evaluate_injective X (whole Z)
    rw [evaluate_wholeMap,evaluate_comp,evaluate_wholeMap,evaluate_wholeMap]
    rfl

theorem E_map (f : X ⟶ Y) : E.map f = wholeMap f := rfl

/-- Full faithfulness without a choice of representatives for the germs. -/
def fullyFaithfulE : E.FullyFaithful where
  preimage f := ObjectProperty.homMk (ObjectProperty.homMk (evaluate f))
  map_preimage {X Y} _ := evaluate_injective X (whole Y) (evaluate_wholeMap _)
  preimage_map f :=
    RedCpxSp.forget.map_injective (evaluate_wholeMap f)

instance full_E : E.Full := fullyFaithfulE.full

instance faithful_E : E.Faithful := fullyFaithfulE.faithful

/-- The full-subcategory-valued functor Z of IV.1.14. -/
def Z : ANM ⥤ RedCpxSp where
  obj A := RedCpxSp.ofSpace A.center A.center_complex A.center_reduced
  map f := ObjectProperty.homMk (ObjectProperty.homMk (centerMap f))
  map_id A := RedCpxSp.forget.map_injective (centerMap_id A)
  map_comp f g := RedCpxSp.forget.map_injective (centerMap_composite f g)

theorem Z_map (f : A ⟶ B) : (Z.map f).hom.hom = centerMap f := rfl

theorem Z_forget : Z ⋙ RedCpxSp.forget = centerFunctor := rfl

end ANM
end
end ANNS.ChapterIV