module

public import ANNSUedaBridge.HermanAxisOverlap

/-! # ANNS III.3.11. Real analytic continuation of a local identification of lifts. -/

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
theorem identify_axis {f : ℝ → ℝ}
    (u : ∀ x : ℝ, AnalyticAt ℂ B (x:ℂ)) (v : AnalyticOnNhd ℝ f univ)
    (e : ∀ᶠ x : ℝ in 𝓝 t, B x = (f x:ℂ)) (y : ℝ) : B y = (f y:ℂ) := by
  have h : AnalyticOnNhd ℝ (fun x : ℝ => (B x).re) univ := fun x _ => (u x).re_ofReal
  have p : AnalyticOnNhd ℝ (fun x : ℝ => (B x).im) univ := fun x _ => (u x).im_ofReal
  have w : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ := fun _ _ => analyticAt_const
  refine Complex.ext ?_ ?_
  · rw [ofReal_re]
    refine h.eqOn_of_preconnected_of_eventuallyEq v isPreconnected_univ
      (mem_univ t) ?_ (mem_univ y)
    filter_upwards [e] with x q
    simp only [q,ofReal_re]
  rw [ofReal_im]
  refine p.eqOn_of_preconnected_of_eventuallyEq w isPreconnected_univ
    (mem_univ t) ?_ (mem_univ y)
  filter_upwards [e] with x q
  simp only [q,ofReal_im]
end Herman
end
end ANNS.ChapterIII.Dynamics
