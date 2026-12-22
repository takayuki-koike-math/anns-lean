module

public import ANNSUedaBridge.CollarPunctures
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.3.12. Filling a puncture while preserving two bounds. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


def fill (H : ℂ → ℂ) (z : ℂ) := update H z (limUnder (𝓝[≠] z) H)

theorem fill_off (H : ℂ → ℂ) (h : z ≠ w) : fill H w z = H z := by
  rw [fill,update_of_ne h]

theorem fill_at (h : Tendsto H (𝓝[≠] z) (𝓝 w)) : fill H z z = w := by
  rw [fill,update_self,h.limUnder_eq]

theorem fill_eq (H : ℂ → ℂ) (h : z ≠ w) : fill H w =ᶠ[𝓝 z] H := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({w}ᶜ : Set ℂ) from h)]
    with u hu
  exact fill_off _ hu

theorem fill_estimates {U : Set ℂ} (o : IsOpen U) (v : ℂ)
    (p : ∀ w ∈ U, w ≠ v → DifferentiableAt ℂ H w ∧ ‖H w‖ ≤ M ∧ ‖H w - 1‖ ≤ N)
    (z : ℂ) (hz : z ∈ U) :
    DifferentiableAt ℂ (fill H v) z ∧ ‖fill H v z‖ ≤ M ∧ ‖fill H v z - 1‖ ≤ N := by
  by_cases e : z = v
  · subst z
    have hr := o.mem_nhds hz
    have h : DifferentiableAt ℂ (fill H v) v :=
      (differentiableOn_update_limUnder_of_bddAbove hr
        (fun w hw => (p w hw.1 hw.2).1.differentiableWithinAt)
        ⟨M,by rintro _ ⟨w,hw,rfl⟩; exact (p w hw.1 hw.2).2.1⟩).differentiableAt hr
    have t : Tendsto (fill H v) (𝓝[≠] v) (𝓝 (fill H v v)) :=
      h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have u : Tendsto H (𝓝[≠] v) (𝓝 (fill H v v)) := by
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact fill_off H hw
    have b : ∀ᶠ w in 𝓝[≠] v, ‖H w‖ ≤ M ∧ ‖H w-1‖ ≤ N := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hr] with w hw hv
      exact (p w hv hw).2
    exact ⟨h,le_of_tendsto u.norm (b.mono fun _ h => h.1),le_of_tendsto (u.sub_const 1).norm (b.mono fun _ h => h.2)⟩
  rw [fill_off H e]
  exact ⟨(p z hz e).1.congr_of_eventuallyEq (fill_eq H e),(p z hz e).2⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
