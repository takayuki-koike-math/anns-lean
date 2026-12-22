module

public import ANNSUedaBridge.WeldingConjugate

/-! # ANNS III.3.11. Complex reflection in the unit circle on one-sided germs. -/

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

open scoped ComplexConjugate

def mirror (z : ℂ) := conj (z⁻¹)

theorem mirror_on (hz : z ∈ rim) : mirror z = z := by
  have e : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,(show ‖z‖ = 1 from hz)]
    simp
  rw [mirror,map_inv₀]
  exact inv_eq_of_mul_eq_one_left e

theorem mirror_tendsto (hz : z ∈ rim) : Tendsto mirror (𝓝 z) (𝓝 z) := by
  have h : ContinuousAt mirror z := Complex.continuous_conj.continuousAt.comp
    (continuousAt_id.inv₀ (unit_ne hz))
  simpa only [mirror_on hz] using h.tendsto

theorem inv_mem (h : z ∈ inside) (w : z ≠ 0) : z⁻¹ ∈ outside := by
  change 1 ≤ ‖z⁻¹‖
  rw [norm_inv]
  exact one_le_inv₀ (norm_pos_iff.mpr w) |>.mpr h

theorem mirror_mem (h : z ∈ inside) (w : z ≠ 0) : mirror z ∈ outside := by
  simpa only [mirror,outside,mem_ofPred_eq,Complex.norm_conj] using inv_mem h w

def reflected (f : ℂ → ℂ) (z : ℂ) := mirror (f (mirror z))

theorem reflected_diff (hz : z ≠ 0) (h : DifferentiableWithinAt ℂ f outside (mirror z))
    (d : f (mirror z) ≠ 0) : DifferentiableWithinAt ℂ (reflected f) inside z := by
  have w := flip_out (x:=z⁻¹) h
  have p : DifferentiableAt ℂ (fun y : ℂ => y⁻¹) z := differentiableAt_inv hz
  have t : ∀ᶠ y in 𝓝[inside] z, y⁻¹ ∈ outside := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)]
      with y hy yn
    exact inv_mem hy yn
  have r := within_comp w p.differentiableWithinAt t
  change DifferentiableWithinAt ℂ (fun x => conj ((f (conj x⁻¹))⁻¹)) inside z
  have eqn : (fun x : ℂ => conj ((f (conj x⁻¹))⁻¹)) =
      fun x => (flip f (x⁻¹))⁻¹ := funext fun _ => map_inv₀ _ _
  rw [eqn]
  exact r.inv (by simpa [flip,mirror,Function.comp_def] using d)

end Welding
end
end ANNS.ChapterIII.Dynamics
