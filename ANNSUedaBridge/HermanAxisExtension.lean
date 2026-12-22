module

public import ANNSUedaBridge.HermanAxisAnalytic

/-! # ANNS III.3.11. Identification of the real restriction by analytic continuation. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.axis_identify (a : PeriodData A d r F J)
    (b : (V:CircleDeg1Lift).translationNumber = A)
    (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    {P : ℝ ≃o ℝ} (q : Normalizes V P)
    (u : ∀ x ∈ physicalSegment A J, physicalAngle A d J x = (P x:ℂ))
    (y : ℝ) :
    quotientLift A d F J y = ((q.next A:CircleDeg1Lift) y:ℂ) := by
  obtain ⟨t,m,n⟩ := exists_between (a.segment_wide b f)
  have h : ∀ x : ℝ, AnalyticAt ℂ (quotientLift A d F J) x :=
    fun x => a.lift_reg (strip_axis (by linarith [a.wide]) x)
  refine identify_axis h (q.next_hol A) (t:=P t) ?_ y
  have j := P.symm.continuous.continuousAt (x:=P t)
  have v : P.symm (P t) ∈ Ioo (axisInterval A J 0) (axisInterval A J 1-1) := by
    rw [P.symm_apply_apply]
    exact ⟨m,n⟩
  filter_upwards [j.eventually (isOpen_Ioo.mem_nhds v)] with x k
  have c := a.unit_overlap u (t:=P.symm x) k
  rw [P.apply_symm_apply] at c
  rw [c,q.unit_next a.long]
end Herman
end
end ANNS.ChapterIII.Dynamics
