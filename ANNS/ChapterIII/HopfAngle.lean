module

public import ANNS.ChapterIII.HopfSmoothPolar

/-! # ANNS III.2.129. A smooth local logarithm for the circle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter
open scoped ContDiff Manifold
attribute [local instance] dimension
local notation "𝕊" => (ModelWithCorners.prod (𝓡 3) (𝓡 1))

def turn (u w : Circle) := (Complex.arg u.val + Complex.arg (u⁻¹ * w : Circle).val) / (2 * Real.pi)

theorem turn_cover (u w : Circle) : circleCover (turn u w) = w := by
  rw [circleCover,turn,mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity),
    Circle.exp_add,Circle.exp_arg,Circle.exp_arg,mul_inv_cancel_left]

theorem turn_smooth (u : Circle) : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (turn u) u := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun w : Circle ↦ (u⁻¹ * w : Circle).val) := by
    let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun t : Circle ↦ t.val) := contMDiff_coe_sphere
    exact hc.comp (contMDiff_const.mul contMDiff_id)
  have hs : (u⁻¹ * u : Circle).val ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  have hl : ContDiffAt ℝ ∞ Complex.log (u⁻¹ * u : Circle).val :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have hi : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun w : Circle ↦ Complex.arg (u⁻¹ * w : Circle).val) u := by
    refine (((Complex.imCLM.contDiff.contDiffAt.comp _ hl).contMDiffAt).comp u (h u)).congr_of_eventuallyEq ?_
    filter_upwards with w
    exact (Complex.log_im _).symm
  have hd : ContDiff ℝ ∞ (fun t : ℝ ↦ (Complex.arg u.val + t) / (2 * Real.pi)) := by fun_prop
  exact (hd.contMDiff _).comp u hi

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
