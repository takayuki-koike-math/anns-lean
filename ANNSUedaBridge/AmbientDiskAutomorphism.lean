module

public import ANNSUedaBridge.AmbientDiskImage

/-! # ANNS III.3.10. The dynamical map is an automorphism on each rotation domain. -/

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
theorem Chart.bijective (w : Chart f μ U h R) (a : Ambient f μ U) :
    BijOn f (region h R) (region h R) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨μ*x,a.rotate hx,(w.equation a hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [w.equation a hx,w.equation a hy] at e
    exact congrArg h (mul_left_cancel₀ a.nonresonant.1 (w.inj a (a.rotate hx) (a.rotate hy) e))
  rintro _ ⟨x,hx,rfl⟩
  have t : μ⁻¹*x ∈ eball (0:ℂ) R := mul_mem (by rw [norm_inv,a.unit,inv_one]) hx
  exact ⟨_,⟨_,t,rfl⟩,by rw [w.equation a t,mul_inv_cancel_left₀ a.nonresonant.1]⟩

theorem Chart.automorphism (w : Chart f μ U h R) (a : Ambient f μ U) :
    BijOn f (region h R) (region h R) ∧ AnalyticOnNhd ℂ f (region h R) ∧
      AnalyticOnNhd ℂ (invFunOn f (region h R)) (region h R) := by
  have v := w.bijective a
  have t : AnalyticOnNhd ℂ f (region h R) := a.hol.mono (image_subset_iff.mpr w.maps)
  refine ⟨v,t,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := v.surjOn hy
  have s := (w.open_image a).mem_nhds hx
  exact Welding.analytic_inv (t _ hx) (Welding.univalent_deriv (t _ hx) s v.injOn) v.injOn s
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
