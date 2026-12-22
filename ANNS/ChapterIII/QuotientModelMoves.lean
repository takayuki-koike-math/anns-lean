module

public import ANNS.ChapterIII.QuotientModelFunctions

/-! # Holomorphic motions of lifts, with no continuity in the choice of motion. -/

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


/-- Any two points of one fiber can be matched by a holomorphic map
over the base. The map need not be invertible. -/
def Moves (A : Functions X) (m : TopCat.of X ⟶ TopCat.of Y) : Prop :=
  ∀ x y, m x = m y → ∃ d : TopCat.of X ⟶ TopCat.of X,
    Nonempty (Map A A d) ∧ d x = y ∧ ∀ z,m (d z) = m z

structure Inverse (m : TopCat.of X ⟶ TopCat.of Y) (V : Opens Y) where
  back : C(↥V,X)
  right : ∀ y, m (back y) = y.val

namespace Inverse
variable (s : Inverse m V)

theorem embedding (e : IsLocalHomeomorph m) : IsOpenEmbedding s.back := by
  refine e.isOpenEmbedding_of_comp ?_ s.back.continuous
  rw [show m ∘ s.back = Subtype.val from funext s.right]
  exact V.isOpen.isOpenEmbedding_subtypeVal

def image (s : Inverse m V) (e : IsLocalHomeomorph m) : Opens X :=
  ⟨range s.back,(s.embedding e).isOpen_range⟩

theorem eq {x : X} (hx : x ∈ range s.back) (y : V) (h : m x = y.val) : x = s.back y := by
  obtain ⟨z,rfl⟩ := hx
  exact congrArg s.back (Subtype.ext ((s.right z).symm.trans h))

theorem along (e : IsLocalHomeomorph m) (a : Moves A m)
    (x : X) (hx : m x ∈ V) :
    ∃ d : TopCat.of X ⟶ TopCat.of X, Nonempty (Map A A d) ∧ d x ∈ s.image e ∧
      ∀ z,d z ∈ s.image e → ∀ y : V, m z = y.val → d z = s.back y := by
  obtain ⟨d,hd,hx',hm⟩ := a x _ (s.right ⟨_,hx⟩).symm
  exact ⟨d,hd,⟨_,hx'.symm⟩,fun z hz y hy => s.eq hz y ((hm z).trans hy)⟩

end Inverse
end ANNS.ChapterIII.SteinCover.QuotientModel
