module

public import ANNSUedaBridge.SiegelEnclosingSchwarz

/-! # ANNS III.3.24. The multiplier in the centered Riemann coordinate. -/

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
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
open ANNS.ChapterIII
theorem disk_center (w : Biholomorphic g h V (ball 0 1)) (e : g 0 = 0)
    (v : (0:ℂ) ∈ V) : h 0 = 0 := by
  have s := w.left v
  rwa [e] at s

theorem disk_derivative (w : Biholomorphic g h V (ball 0 1)) :
    deriv h 0 ≠ 0 :=
  Welding.univalent_deriv (w.backward _ (mem_ball_self zero_lt_one))
    (ball_mem_nhds _ zero_lt_one) w.symm.bijOn.injOn

theorem disk_multiplier (a : Ambient f μ U) (w : Biholomorphic g h V (ball 0 1))
    (e : g 0 = 0) (v : (0:ℂ) ∈ V) :
    onDisk f g h 0 = 0 ∧ deriv (onDisk f g h) 0 = μ := by
  have j := disk_center w e v
  have z := w.backward _ (mem_ball_self zero_lt_one)
  have y := (a.hol _ a.origin).differentiableAt
  have b := (w.forward _ v).differentiableAt
  have t : g ∘ h =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with x p using w.right p
  have l := t.deriv_eq
  rw [deriv_comp 0 (by rw [j];exact b) z.differentiableAt,j,deriv_id] at l
  have k : DifferentiableAt ℂ f (h 0) := by rwa [j]
  constructor
  · rw [onDisk,comp_apply,comp_apply,j,a.zero,e]
  rw [onDisk,deriv_comp 0 (by rw [comp_apply,j,a.zero];exact b)
    (k.comp 0 z.differentiableAt),deriv_comp 0 k z.differentiableAt,comp_apply,
    j,a.zero,a.first,mul_left_comm,l,mul_one]
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
