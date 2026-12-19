module

public import ANNS.ChapterIII.EuclideanBallStein
public import ANNS.ChapterIII.DolbeaultDomainVanishing

/-! # ANNS III.2.117. Vanishing and global primitives on the whole open Euclidean ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Domains
open Coherence
set_option backward.defeqAttrib.useBackward true

open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault

variable {R : ℝ} {p q r : ℕ}

theorem ball_bundle (E : Object (Atlas.domain (ball n R)) r) (p q : ℕ) :
    Subsingleton (Dol E.data p (q+1)) ∧ Subsingleton (DolK E.data p (q+1)) :=
  ⟨domain_vanishing (ball_convex n R) E p q,domain_currents (ball_convex n R) E p q⟩

/-- ANNS v1.2, Example III.2.117. The scalar case in the degrees of the text.
The proof works also for the empty set at radius zero and for p > n. -/
theorem example_2_117 (_hR : 0 < R) (_hp : p ≤ n) (hq : 1 ≤ q) :
    Subsingleton (scalar (Atlas.domain (ball n R)) p q) := by
  cases q with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hq)
  | succ q => exact (ball_bundle (Line.trivial (Atlas.domain (ball n R))) p q).1

theorem ball_solve (E : Object (Atlas.domain (ball n R)) r)
    (g : E.data.Form ⊤ p (q+1)) (hg : E.data.dbar ⊤ p (q+1) g = 0) :
    ∃ f : E.data.Form ⊤ p q, E.data.dbar ⊤ p q f = g :=
  solve (ball_convex n R) E g hg

theorem ball_solve_current (E : Object (Atlas.domain (ball n R)) r)
    (g : E.data.CurrentForm ⊤ p (q+1)) (hg : E.data.currentDbar ⊤ p (q+1) g = 0) :
    ∃ f : E.data.CurrentForm ⊤ p q, E.data.currentDbar ⊤ p q f = g :=
  solve_currents (ball_convex n R) E g hg

end Domains

end ANNS.ChapterIII.ComplexGeometry
