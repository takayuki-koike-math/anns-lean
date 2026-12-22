module

public import ANNS.ChapterIII.QuotientModelMoves

/-! # Pullback of scalar sections by any one local inverse. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}

namespace Inverse
open Oka.Stein.Open
variable (s : Inverse m V)
    (e : IsLocalHomeomorph m) (hs : Surjective m) (a : Moves A m)
    {D : Opens V}

def point (y : up V D) : V := ⟨y.val,up_le V y.property⟩

theorem inside (y : up V D) : point y ∈ D := (up_mem V (point y)).mp y.property

include e a in
theorem regular (h : MapsTo s.back D U) (b : Coeff A.R U) :
    Regular A m (V:=up V D)
      (fun y => A.ev ⟨s.back (point y),h (inside y)⟩ b) := by
  apply glue (g:=fun x : pre m (up V D) =>
    A.ev ⟨s.back (point (over m _ x)),h (inside (over m _ x))⟩ b)
  intro x
  let y := point (over m _ x)
  obtain ⟨d,⟨hd⟩,hx,he⟩ := s.along e a x y.property
  have hx' : d x ∈ U := (he _ hx y rfl).symm ▸ h (inside (over m _ x))
  let T := pre m (up V D) ⊓ (pre d (s.image e) ⊓ pre d U)
  have i : T ≤ pre m (up V D) := inf_le_left
  have j : T ≤ pre d U := inf_le_right.trans inf_le_right
  refine ⟨T,i,⟨x.property,hx,hx'⟩,ρ A.R j (pull hd.ringMap U b),fun z => ?_⟩
  exact (A.res j z _).trans ((hd.ev b ⟨_,j z.property⟩).trans
    (congrArg (fun t : U => A.ev t b) (Subtype.ext
      (he z.val z.property.2.1 (point (over m _ ⟨_,i z.property⟩)) rfl))))

end Inverse
end ANNS.ChapterIII.SteinCover.QuotientModel
