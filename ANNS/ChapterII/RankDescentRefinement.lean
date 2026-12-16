module

public import ANNS.ChapterII.RankDescentClassification

/-! # ANNS II.3.103. Arbitrary common refinements induce the same classification. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

namespace Cocycle

structure Change (A B : Cocycle X r) (ι : Type u) where
  W : ι → Opens X
  cover : iSup W = ⊤
  l : ι → A.I
  rgt : ι → B.I
  left : ∀ i, W i ≤ A.U (l i)
  right : ∀ i, W i ≤ B.U (rgt i)
  ψ : ∀ i, GLr r (W i)
  compatible : ∀ i j {T : Opens X} (h : T ≤ W i) (k : T ≤ W j),
    resGL h (ψ i) * A.g (l i) (l j) (h.trans (left i)) (k.trans (left j)) =
      B.g (rgt i) (rgt j) (h.trans (right i)) (k.trans (right j)) * resGL k (ψ j)

namespace Change
variable {A B : Cocycle X r} {ι : Type u} (D : Change A B ι)

def source : Frames A.moduleSheaf r :=
  ⟨ι,D.W,D.cover,fun i ↦ (A.basis (D.l i)).restrict (D.left i)⟩

def target : Frames B.moduleSheaf r :=
  ⟨ι,D.W,D.cover,fun i ↦ (B.basis (D.rgt i)).restrict (D.right i)⟩

theorem source_g (i j : ι) (h : T ≤ D.W i) (k : T ≤ D.W j) :
    D.source.transition.g i j h k =
      A.g (D.l i) (D.l j) (h.trans (D.left i)) (k.trans (D.left j)) :=
  (D.source.transition_g i j h k).trans (A.change_g _ _ _ _)

theorem target_g (i j : ι) (h : T ≤ D.W i) (k : T ≤ D.W j) :
    D.target.transition.g i j h k =
      B.g (D.rgt i) (D.rgt j) (h.trans (D.right i)) (k.trans (D.right j)) :=
  (D.target.transition_g i j h k).trans (B.change_g _ _ _ _)

theorem comm (i j : ι) (h : T ≤ D.W i) (k : T ≤ D.W j) :
    resGL h (D.ψ i) * D.source.transition.g i j h k =
      D.target.transition.g i j h k * resGL k (D.ψ j) := by
  rw [D.source_g,D.target_g,D.compatible]

end Change
end Cocycle

end ANNS.ChapterII.Ringed.RankDescent
