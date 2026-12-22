module

public import ANNSUedaBridge.HermanStripAverage

/-! # ANNS III.3.11. The limiting real map is an analytic semiconjugacy of degree one. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}

structure MeanLimit (L : CircleDeg1Lift) (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  monotone : Monotone f
  period : ∀ x, f (x+1) = f x + 1
  smooth : AnalyticOnNhd ℝ f univ
  factor : ∀ x, f (L x) = f x + L.translationNumber

theorem Traps.mean_limit (a : Traps V F r R) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (strip (r/2)) ∧
      (∀ x : ℝ, (G x).im = 0) ∧ MeanLimit (V:CircleDeg1Lift) (fun x => (G x).re) := by
  obtain ⟨H,φ,j,o,u⟩ := a.normal
  have p : 0 < r/2 := by linarith [a.inner]
  let L := (V:CircleDeg1Lift)
  have b (x : ℝ) : Tendsto (fun n => (realMean L (φ n) x : ℂ)) atTop (𝓝 (H x)) := by
    apply (u.tendsto_at (strip_axis p x)).congr
    exact fun i => a.mean_axis _ _
  have c (x : ℝ) : Tendsto (fun n => realMean L (φ n) x) atTop (𝓝 (H x).re) :=
    (continuous_re.tendsto _).comp (b x)
  refine ⟨H,o,?_,⟨?_,?_,?_,fun x _ => (o _ (strip_axis p x)).re_ofReal,?_⟩⟩
  · intro x
    exact tendsto_nhds_unique ((continuous_im.tendsto _).comp (b x))
      (tendsto_const_nhds (x:=(0:ℝ)))
  · exact tendsto_nhds_unique (c 0) (tendsto_const_nhds.congr fun _ => (mean_zero L _).symm)
  · exact fun x y l => le_of_tendsto_of_tendsto' (c x) (c y) fun i => mean_monotone L _ l
  · intro x
    refine tendsto_nhds_unique (c (x+1)) (((c x).add_const 1).congr' ?_)
    filter_upwards [j.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi
    exact (mean_period L hi x).symm
  intro x
  apply sub_eq_iff_eq_add'.mp
  exact tendsto_nhds_unique ((c (L x)).sub (c x))
    (((L.tendsto_translationNumber x).comp j.tendsto_atTop).congr fun _ => (mean_change L _ x).symm)

end Herman
end
end ANNS.ChapterIII.Dynamics
