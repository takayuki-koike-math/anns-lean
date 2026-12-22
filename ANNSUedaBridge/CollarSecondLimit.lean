module

public import ANNSUedaBridge.CollarBuffers

/-! # ANNS III.3.12. The two lifts have the same limiting translation. -/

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


theorem Collar.tendsto (d : Collar A F J) : Tendsto J topEnd topEnd :=
  top_of_near tendsto_id (Eventually.of_forall d.near)

theorem Collar.shift_limit (d : Collar A F J) :
    Tendsto (fun z => transition A F (J z) - (J z+A)) topEnd (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun z => 1/100000 * Real.exp (-(J z).im))
    _ ((decay_limit _).comp d.tendsto)
  filter_upwards [(im_limit.comp d.tendsto).eventually (eventually_ge_atTop 1)] with z hz
  have hy : 0 < (J z).im := zero_lt_one.trans_le hz
  rw [transition,ite_eq_left hy,add_sub_cancel_left]
  exact d.decay.bound _ (by linarith)

theorem Collar.second_limit (d : Collar A F J) :
    ∃ c : ℂ, Tendsto (fun z => second A F J z-z) topEnd (𝓝 c) := by
  obtain ⟨c,h⟩ := d.limit
  have p : Tendsto (fun z : ℂ => z+A) topEnd topEnd := by
    rw [topEnd,tendsto_comap_iff]
    simpa [comp_def] using! im_limit
  have e : Tendsto (fun z => transition A F (J z) - (J z+A) + (J z-z)) topEnd (𝓝 c) :=
    by simpa only [zero_add] using d.shift_limit.add h
  refine ⟨c,?_⟩
  rw [tendsto_def]
  intro U hU
  filter_upwards [tendsto_def.mp (h.comp p) U hU,tendsto_def.mp e U hU] with z hz he
  change second A F J z-z ∈ U
  rw [second]
  split
  · rw [sub_sub,add_comm (A:ℂ)]
    exact hz
  rw [show transition A F (J z) - A - z = transition A F (J z) - (J z+A) + (J z-z) by abel]
  exact he

end Renormalization
end
end ANNS.ChapterIII.Dynamics
