module

public import ANNS.ChapterII.FramePullbackRank

/-! # ANNS II.3.99, II.3.103–104. Transition and rectangular morphism matrices transform by applying the structure morphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

open Matrix

theorem matrix (e : Triv M U r) (g : Triv N V s) (u : M ⟶ N)
    (h : T ≤ U) (k : T ≤ V) (i : Fin s) (j : Fin r) :
    (triv f e).matrix (triv f g) ((inverse f).map u) (le f h) (le f k) i j =
      ringMap f T (e.matrix g u h k i j) := by
  rw [Triv.matrix_basis,Triv.matrix_basis,triv_basis f e h,← pullSection_natural,
    triv_coord f g k]

def onGL (T : Opens Y) (r : ℕ) : GLr r T →* GLr r (preimage f T) :=
  GeneralLinearGroup.map (ringMap f T)

theorem change (e : Triv M U r) (g : Triv M V r) (h : T ≤ U) (k : T ≤ V) :
    (triv f e).change (triv f g) (le f h) (le f k) = onGL f T r (e.change g h k) := by
  apply Units.ext
  ext i j
  change _ = ringMap f T ((e.change g h k).val i j)
  rw [Triv.change_eq,Triv.change_eq,← matrix f g e (𝟙 M) k h,(inverse f).map_id]

theorem transition (b : Frames M r) (i j : b.I) :
    (frames f b).transition.matrix i j =
      onGL f (b.U i ⊓ b.U j) r (b.transition.matrix i j) :=
  change f (b.e i) (b.e j) (T := b.U i ⊓ b.U j) inf_le_left inf_le_right

theorem line (b : Frames M 1) (i j : b.I) (h : T ≤ b.U i) (k : T ≤ b.U j) :
    coeff ((frames f b).line.frame i) ((frames f b).line.frame j) (le f h) (le f k) =
      ringMap f T (coeff (b.line.frame i) (b.line.frame j) h k) := by
  change coeff (triv f (b.e i)).lineFrame (triv f (b.e j)).lineFrame _ _ =
    ringMap f T (coeff (b.e i).lineFrame (b.e j).lineFrame _ _)
  rw [Triv.line_change,Triv.line_change,change f (b.e i) (b.e j) h k]
  rfl

end ANNS.ChapterII.Ringed.FramePullback
