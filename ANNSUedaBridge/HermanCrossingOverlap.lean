module

public import ANNSUedaBridge.HermanCrossingShift

/-! # ANNS III.3.11. Uniqueness on each overlap by the identity principle. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}
variable {u : ℝ}

theorem re_box (p : z ∈ box x r) : (z.re:ℂ) ∈ box x r :=
  ⟨by rw [ofReal_re]; exact p.1,by rw [ofReal_im,abs_zero]; linarith [abs_nonneg z.im,p.2]⟩

theorem BoxChart.agree (a : BoxChart W u x r G) (b : BoxChart W u y r F)
    (p : z ∈ box x r) (j : z ∈ box y r) : G z = F z := by
  have t : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => by simpa using h)
  have q : ∀ᶠ w : ℝ in 𝓝[≠] z.re, G w = F w := by
    have d := ((box_open x r).inter (box_open y r)).mem_nhds
      (show (z.re:ℂ) ∈ box x r ∩ box y r from ⟨re_box p,re_box j⟩)
    filter_upwards [Complex.continuous_ofReal.continuousWithinAt d] with w h
    exact (a.axis w h.1).trans (b.axis w h.2).symm
  exact (a.hol.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (b.hol.mono inter_subset_right) ((box_convex x r).inter (box_convex y r)).isPreconnected
    ⟨re_box p,re_box j⟩ (t.frequently q.frequently) ⟨p,j⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
