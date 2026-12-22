module

public import ANNSUedaBridge.WeldingRemainder

/-! # ANNS III.3.11. A family of exterior poles at a boundary point. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

/-- The open disk of radius t about pole(t) lies in the complement
and its boundary passes through x. -/
def Poles (U : Set ℂ) (x : ℂ) (pole : ℝ → ℂ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖x-pole t‖ = t ∧ ∀ z ∈ closure U, t ≤ ‖z-pole t‖

theorem Poles.ne (p : Poles U x pole) (ht : 0 < t) (v : t ≤ 1) (h : z ∈ closure U) :
    z - pole t ≠ 0 := norm_pos_iff.mp (ht.trans_le ((p t ht v).2 z h))

theorem Poles.from_below (p : Poles U x pole) (ht : 0 < t)
    (v : t ≤ 1) (h : z ∈ closure U) :
    ‖z-x‖ ≤ 2*‖z-pole t‖ := by
  obtain ⟨a,b⟩ := p t ht v
  have w := norm_sub_le_norm_sub_add_norm_sub z (pole t) x
  rw [norm_sub_rev (pole t),a] at w
  linarith [b z h]

theorem Poles.from_above (p : Poles U x pole) (ht : 0 < t)
    (v : t ≤ 1) (h : ‖z-x‖ ≤ t) :
    ‖z-pole t‖ ≤ 2*t := by
  have w := norm_sub_le_norm_sub_add_norm_sub z x (pole t)
  linarith [(p t ht v).1]

theorem Poles.two_ne (p : Poles U x pole) (hr : 0 < r) (vr : r ≤ 1)
    (ht : 0 < t) (vt : t ≤ 1) (h : z ∈ closure U) :
    (z-pole r)*(z-pole t) ≠ 0 :=
  mul_ne_zero (p.ne hr vr h) (p.ne ht vt h)

end Welding
end
end ANNS.ChapterIII.Dynamics
