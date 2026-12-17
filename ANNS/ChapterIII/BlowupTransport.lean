module

public import ANNS.ChapterIII.BlowupLocus
public import ANNS.ChapterIII.BlowupDifferential

/-! # ANNS III.2.15. Over the exceptional divisor a change of charts is its projectivized differential. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable (d a : Center A p n)

theorem projective_self (l : Direction n) : (c.projective c).e l = l := by
  induction l using Projectivization.ind with
  | h v hv =>
    rw [projective,ProjectiveAtlas.change_mk]
    congr 1
    exact c.tangent_self v

theorem projective_comp (l : Direction n) : (c.projective a).e l =
    (d.projective a).e ((c.projective d).e l) := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [projective,ProjectiveAtlas.change_mk]
    congr 1
    exact c.tangent_comp d a v

variable [T1Space X]

def transport (z : c.space) : d.space :=
  match (show Points p n from z) with
  | .above l => d.exceptional ((c.projective d).e l)
  | .outside x h => Points.outside x h

theorem transport_exceptional (l : Direction n) :
    c.transport d (c.exceptional l) = d.exceptional ((c.projective d).e l) := rfl

theorem transport_proj (z : c.space) : d.proj (c.transport d z) = c.proj z := by
  cases z <;> rfl

theorem transport_self (z : c.space) : c.transport c z = z := by
  cases z with
  | outside _ _ => rfl
  | above l => exact congrArg c.exceptional (c.projective_self l)

theorem transport_comp (z : c.space) :
    c.transport a z = d.transport a (c.transport d z) := by
  cases z with
  | outside _ _ => rfl
  | above l => exact congrArg a.exceptional (c.projective_comp d a l)

def change : c.space ≃ d.space where
  toFun := c.transport d
  invFun := d.transport c
  left_inv z := (c.transport_comp d c z).symm.trans (c.transport_self z)
  right_inv z := (d.transport_comp c d z).symm.trans (d.transport_self z)

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
