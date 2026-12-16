module

public import ANNS.ChapterII.FlatExtensionHomotopy

/-! # II.3.117. First Čech cohomology with locally constant coefficients is homotopy invariant -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
open Topology Filter unitInterval


variable {Y T : TopCat.{0}} {ι κ G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (hc : c.IsFlat)

abbrev Group₁ (X : TopCat.{0}) (G : Type) [CommGroup G] := Global (sheaf X G) 1

def action (G : Type) [CommGroup G] [TopologicalSpace G]
    (f : C(Y,X)) (a : Group₁ X G) : Group₁ Y G :=
  let w := (cech_surjective (G := G) a).choose_spec
  cech (X := Y) (w.choose.pullback f) (w.choose.pullback_isFlat f w.choose_spec.choose)

theorem action_cech (f : C(Y,X)) :
    action G f (cech c hc) =
      cech (X := Y) (c.pullback f) (c.pullback_isFlat f hc) := by
  let w := (cech_surjective (G := G) (cech c hc)).choose_spec
  exact class_pullback w.choose w.choose_spec.choose c hc w.choose_spec.choose_spec f

theorem action_comp (f : C(Y,X)) (g : C(T,Y)) (a : Group₁ X G) :
    action G g (action G f a) = action G (f.comp g) a := by
  obtain ⟨ι,c,hc,rfl⟩ := cech_surjective a
  rw [action_cech,action_cech,action_cech]
  rfl

theorem action_id (a : Group₁ X G) : action G (ContinuousMap.id X) a = a := by
  obtain ⟨ι,c,hc,rfl⟩ := cech_surjective a
  rw [action_cech]
  rfl

theorem action_homotopic {f g : C(Y,X)} (h : ContinuousMap.Homotopic f g)
    (a : Group₁ X G) : action G f a = action G g a := by
  obtain ⟨ι,c,hc,rfl⟩ := cech_surjective a
  rw [action_cech,action_cech]
  exact class_homotopy c hc h

end Extension
end FlatClass
end ANNS.ChapterII.Transition
