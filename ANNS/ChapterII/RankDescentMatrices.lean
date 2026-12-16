module

public import ANNS.ChapterII.RankDescentLaws

/-! # ANNS II.3.103. Local matrices on the common refinement of two covers. -/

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
variable (A : Cocycle X r) (B : Cocycle X s)

abbrev common (p : A.I × B.I) := A.U p.1 ⊓ B.U p.2

theorem common_cover : iSup (A.common B) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup A.U by rw [A.cover]; exact hx)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup B.U by rw [B.cover]; exact hx)
  exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩

/-- No maximal-rank or locally constant-rank assumption on the matrices. -/
@[ext] structure Matrices (A : Cocycle X r) (B : Cocycle X s) where
  localMatrix : ∀ p, Rect r s (A.common B p)
  commute : ∀ p q {T : Opens X} (h : T ≤ A.common B p) (k : T ≤ A.common B q),
    resMat h (localMatrix p) * (A.g p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left)).val =
      (B.g p.2 q.2 (h.trans inf_le_right) (k.trans inf_le_right)).val * resMat k (localMatrix q)

end Cocycle

namespace Frames
variable (b : Frames M r) (d : Frames N s)

abbrev common (p : b.I × d.I) := b.U p.1 ⊓ d.U p.2

theorem common_cover : iSup (b.common d) = ⊤ := b.transition.common_cover d.transition

def matrices (u : M ⟶ N) : Cocycle.Matrices b.transition d.transition where
  localMatrix p := (b.e p.1).matrix (d.e p.2) u inf_le_left inf_le_right
  commute p q _ h k := by
    rw [Triv.matrix_res,Triv.matrix_res,b.transition_g,d.transition_g]
    exact Triv.matrix_change _ _ _ _ _ _ _ _ _

theorem matrices_apply (u : M ⟶ N) (p : b.I × d.I) (h : T ≤ b.common d p) (x : sec M T) :
    resMat h ((b.matrices d u).localMatrix p) *ᵥ (b.e p.1).coord (h.trans inf_le_left) x =
      (d.e p.2).coord (h.trans inf_le_right) (u.val.app (op T) x) := by
  rw [matrices]
  dsimp only
  rw [Triv.matrix_res,Triv.matrix_coord]

end Frames

end ANNS.ChapterII.Ringed.RankDescent
