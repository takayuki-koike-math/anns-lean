module

public import ANNSUedaBridge.AmbientDiskChart

/-! # ANNS III.3.10. Global continuation of (251) on every admissible disc. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
theorem Chart.equation (w : Chart f μ U h R) (a : Ambient f μ U) (v : z ∈ eball (0:ℂ) R) :
    f (h z) = h (μ*z) := by
  have t : AnalyticOnNhd ℂ (f ∘ h) (eball 0 R) :=
    fun _ l => (a.hol _ (w.maps l)).comp (w.hol _ l)
  have s : AnalyticOnNhd ℂ (h ∘ fun y => μ*y) (eball 0 R) :=
    fun _ l => (w.hol _ (a.rotate l)).comp (analyticAt_const.mul analyticAt_id)
  exact eqOn t s w.linear.equation v

theorem Chart.orbit (w : Chart f μ U h R) (a : Ambient f μ U) (v : z ∈ eball (0:ℂ) R)
    (n : ℕ) : f^[n] (h z) = h (μ^n*z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,w.equation a (mul_mem (by
      rw [norm_pow,a.unit,one_pow]) v),pow_succ',mul_assoc]

theorem Chart.series (w : Chart f μ U h R) (a : Ambient f μ U)
    (l : Linearizing f μ g) (t : HasFPowerSeriesAt g p 0) : HasFPowerSeriesOnBall h p 0 R := by
  obtain ⟨_,k⟩ := a.hol _ a.origin
  have e := unique k a.zero a.first a.nonresonant l w.linear
  exact has_series (t.congr e) w.hol w.pos
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
