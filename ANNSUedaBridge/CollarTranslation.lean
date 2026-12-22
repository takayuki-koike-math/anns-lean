module

public import ANNSUedaBridge.CollarPeriod

/-! # ANNS III.3.12. Limit of the lifted inverse translation at the upper end. -/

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


/-- The limit is formulated for arbitrary approaches through the allowed strip.
In particular no continuously chosen representatives of the entire punctured
disk are required. -/
theorem Collar.slide_limit (d : Collar A F J) {ι : Type*} {l : Filter ι} {V : ι → ℂ}
    (h : Tendsto V l topEnd) (e : ∀ᶠ i in l, Allowed A (V i)) :
    Tendsto (fun i => slide A F J (V i) - V i) l (𝓝 (-1)) := by
  let W := slide A F J ∘ V
  have hw : Tendsto W l topEnd := by
    refine top_of_near (M := 2) h ?_
    filter_upwards [e] with i hi
    apply (norm_sub_le_norm_sub_add_norm_sub _ (V i-1) _).trans
    rw [show V i-1-V i = -1 by abel,norm_neg,norm_one]
    exact (add_le_add_left (d.slide_near hi) _).trans (by norm_num)
  obtain ⟨c,hc⟩ := d.second_limit
  have t := ((hc.comp h).sub (hc.comp hw)).sub_const 1
  rw [sub_self,zero_sub] at t
  apply t.congr'
  filter_upwards [e,(im_limit.comp h).eventually (eventually_ge_atTop 4)] with i hi ht
  have hy : 3 < |(V i).im| := lt_abs.mpr (.inl (by simpa only [comp_apply] using
    (lt_of_lt_of_le (by norm_num : (3:ℝ)<4) ht)))
  have u : second A F J (W i) = second A F J (V i) - 1 := by
    dsimp only [W,comp_apply]
    rw [slide,ite_eq_left hy]
    exact (d.high_step hi hy).1.step.1
  change second A F J (V i) - V i - (second A F J (W i) - W i) - 1 = W i - V i
  rw [u]
  ring

end Renormalization
end
end ANNS.ChapterIII.Dynamics
