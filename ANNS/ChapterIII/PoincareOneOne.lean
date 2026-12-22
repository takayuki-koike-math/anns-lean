module

public import ANNS.ChapterIII.RealPoincare
public import ANNS.ChapterIII.CurrentHorizontalKernel
public import ANNS.ChapterIII.RealOneOnePotential

/-! # ANNS III.2.118. Comparing restrictions, the total differential and smooth primitives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent WithFrame Connection
open TensorProduct

namespace Potentials

theorem neighbourhood (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ V ≤ Ω ∧ StarConvex ℝ x (V : Set (H n)) := by
  obtain ⟨r,hr,i⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  exact ⟨⟨ball x r,isOpen_ball⟩,mem_ball_self hr,i,(convex_ball x r).starConvex (mem_ball_self hr)⟩

theorem restrict_onForms (h : V ≤ Ω) (s : Side) (v : Local Ω) :
    restrictSmooth h (onForms Ω s v) = onForms V s (restrictSmooth h v) := by
  apply asCurrent_injective
  rw [← asCurrent_res,← asCurrent_derivative,restriction_commutes,asCurrent_res,asCurrent_derivative]

theorem restrict_smooth_d (h : V ≤ Ω) (v : Local Ω) :
    restrictSmooth h (d (direction Ω) v) = d (direction V) (restrictSmooth h v) := by
  change restrictSmooth h (onForms Ω .hol v + onForms Ω .anti v) = _
  rw [map_add,restrict_onForms,restrict_onForms]
  rfl

theorem restrict_current_d (h : V ≤ Ω) (v : Field (Current Ω) n) :
    restrict h (d (currentDirection Ω) v) = d (currentDirection V) (restrict h v) := by
  change restrict h (onCurrents Ω .hol v + onCurrents Ω .anti v) = _
  rw [map_add,restriction_commutes,restriction_commutes]
  rfl

theorem asCurrent_d (v : Local Ω) :
    d (currentDirection Ω) (asCurrent Ω v) = asCurrent Ω (d (direction Ω) v) := by
  change onCurrents Ω .hol (asCurrent Ω v) + onCurrents Ω .anti (asCurrent Ω v) = _
  rw [asCurrent_derivative,asCurrent_derivative,← map_add]
  rfl

theorem one_form {w : Local Ω} (h : w ∈ totalDegree Ω 1) :
    ∃ u ∈ degree Ω 1 0, ∃ v ∈ degree Ω 0 1, u + v = w := by
  apply Submodule.mem_sup.mp
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,hpq,ht⟩ := h
    rcases (show (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Submodule.mem_sup_left ht
    exact Submodule.mem_sup_right ht
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

theorem smooth_primitive (h : StarConvex ℝ x (Ω : Set (H n))) {w : Local Ω}
    (ht : w ∈ totalDegree Ω 2) (hc : d (direction Ω) w = 0) :
    ∃ u ∈ degree Ω 1 0, ∃ v ∈ degree Ω 0 1, w = d (direction Ω) (u + v) := by
  obtain ⟨u,hu,v,hv,e⟩ := one_form (Radial.homotopy_total h ht)
  exact ⟨u,hu,v,hv,by rw [e,Radial.primitive h ht hc]⟩

end Potentials

end ANNS.ChapterIII.LocalDolbeault
