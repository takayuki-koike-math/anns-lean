module

public import ANNS.ChapterII.RankDescentHom

/-! # ANNS II.3.103. A common-refinement change of frame in arbitrary rank. -/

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

/-- A gauge from A to B on the common refinement. -/
@[ext] structure Gauge (A B : Cocycle X r) where
  ψ : ∀ p, GLr r (A.common B p)
  commute : ∀ p q {T : Opens X} (h : T ≤ A.common B p) (k : T ≤ A.common B q),
    resGL h (ψ p) * A.g p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left) =
      B.g p.2 q.2 (h.trans inf_le_right) (k.trans inf_le_right) * resGL k (ψ q)

namespace Gauge
variable {A B : Cocycle X r} (u : Gauge A B)

theorem conjugate (p q : A.I × B.I) (h : T ≤ A.common B p) (k : T ≤ A.common B q) :
    B.g p.2 q.2 (h.trans inf_le_right) (k.trans inf_le_right) =
      resGL h (u.ψ p) * A.g p.1 q.1 (h.trans inf_le_left) (k.trans inf_le_left) *
        (resGL k (u.ψ q))⁻¹ := by
  rw [u.commute p q h k,mul_inv_cancel_right]

def matrices : Matrices A B where
  localMatrix p := (u.ψ p).val
  commute p q _ h k := congrArg Units.val (u.commute p q h k)

theorem bijective (p : A.I × B.I) (h : T ≤ A.common B p) :
    Function.Bijective (resMat h (u.matrices.localMatrix p)).mulVec :=
  (act (resGL h (u.ψ p))).bijective

end Gauge
end Cocycle

namespace Frames
variable (b : Frames M r) (d : Frames N r)

def gauge (u : M ≅ N) : b.transition.Gauge d.transition where
  ψ p := (b.e p.1).isoMatrix (d.e p.2) u inf_le_left inf_le_right
  commute p q _ h k := by
    rw [Triv.isoMatrix_res,Triv.isoMatrix_res,b.transition_g,d.transition_g]
    exact Units.ext (Triv.matrix_change _ _ _ _ u.hom _ _ _ _)

def ofGauge (u : b.transition.Gauge d.transition) : M ≅ N :=
  (b.localMap d u.matrices).iso (b.common_cover d)
    (b.assemble_bijective d u.matrices (fun p _ h ↦ u.bijective p h))

theorem gauge_hom (u : M ≅ N) : (b.gauge d u).matrices = b.matrices d u.hom := rfl

theorem iso_iff : Nonempty (M ≅ N) ↔ Nonempty (b.transition.Gauge d.transition) :=
  ⟨fun ⟨u⟩ ↦ ⟨b.gauge d u⟩,fun ⟨u⟩ ↦ ⟨b.ofGauge d u⟩⟩

end Frames

end ANNS.ChapterII.Ringed.RankDescent
