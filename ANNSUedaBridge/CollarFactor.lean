module

public import ANNSUedaBridge.CollarStrip

/-! # ANNS III.3.12. Local descent and the end filter. -/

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


/-- A local factor through the exponential covering is automatically holomorphic. -/
theorem analytic_factor (hA : 0 < A)
    (e : (G ∘ deck A) =ᶠ[𝓝 z] H) (h : DifferentiableAt ℂ H z) :
    DifferentiableAt ℂ G (deck A z) := by
  obtain ⟨m,hm,hd⟩ := deck_strict hA z
  let p := hd.localInverse _ _ _ hm
  have hp := (hd.to_localInverse hm).hasDerivAt.differentiableAt
  have he : p (deck A z) = z := (hd.eventually_left_inverse hm).self_of_nhds
  have hh : DifferentiableAt ℂ H (p (deck A z)) := by rwa [he]
  have ht : Tendsto p (𝓝 (deck A z)) (𝓝 z) := by
    simpa only [he] using (show Tendsto p _ (𝓝 (p (deck A z))) from hp.continuousAt.tendsto)
  apply (hh.comp (deck A z) hp).congr_of_eventuallyEq
  filter_upwards [ht.eventually e,hd.eventually_right_inverse hm] with w hw hv
  change G w = H (p w)
  exact (congrArg G hv.symm).trans hw

theorem deck_top {ι : Type*} {l : Filter ι} {V : ι → ℂ} (hA : 0 < A) :
    Tendsto (deck A ∘ V) l (𝓝 0) ↔ Tendsto V l topEnd := by
  rw [topEnd,tendsto_comap_iff]
  constructor
  · intro h
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [h.eventually (ball_mem_nhds _ (Real.exp_pos (-(2*Real.pi*r/A))))] with i hi
    rw [dist_zero_right,comp_apply,deck_norm,Real.exp_lt_exp,neg_lt_neg_iff,
      div_lt_div_iff_of_pos_right hA,mul_lt_mul_iff_right₀ (by positivity)] at hi
    exact hi.le
  intro h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [comp_def,deck_norm]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_const_nhds (x := 2*Real.pi)).pos_mul_atTop (by positivity) h |>.atTop_div_const hA))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
