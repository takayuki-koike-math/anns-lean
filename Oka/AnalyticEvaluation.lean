module

public import Oka.AmbientBanach

/-! Evaluation of a bounded holomorphic function and its derivative depend
continuously on both the function and the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {G : Opens V} {z : V}
namespace BoundedHolomorphic


omit [FiniteDimensional ℂ V] in
theorem uniform {a : ℕ → BoundedHolomorphic G} {b : BoundedHolomorphic G}
    (h : Tendsto a atTop (𝓝 b)) :
    TendstoLocallyUniformlyOn (fun n => (a n).function) b.function atTop G := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  have ht := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (continuous_subtypeVal.continuousAt.tendsto.comp h)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with n hn x hx
  unfold function
  rw [extend_mem _ x hx,extend_mem _ x hx]
  exact hn ⟨x,hx⟩

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem diagonal {F : Type} [MetricSpace F] {f : ℕ → V → F} {g : V → F}
    (hz : z ∈ G) (hg : ContinuousAt g z)
    (h : TendstoLocallyUniformlyOn f g atTop G) {x : ℕ → V}
    (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (g z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,ht,he⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h _ (half_pos hε) _ hz
  rw [nhdsWithin_eq_nhds.mpr (G.isOpen.mem_nhds hz)] at ht
  filter_upwards [hx ht,he,Metric.tendsto_nhds.mp (hg.tendsto.comp hx) _ (half_pos hε)]
    with n hn hn' hn''
  exact lt_of_le_of_lt (dist_triangle _ (g (x n)) _) ((add_lt_add
    ((dist_comm _ _).trans_lt (hn' _ hn)) hn'').trans_eq (add_halves _))

omit [FiniteDimensional ℂ V] in
theorem at_point (a : BoundedHolomorphic G) (hz : z ∈ G) :
    ContinuousAt (fun p : BoundedHolomorphic G × V => p.1.function p.2) (a,z) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  exact diagonal hz (a.analytic _ hz).continuousAt (uniform hu.fst_nhds) hu.snd_nhds

theorem derivative (a : BoundedHolomorphic G) (hz : z ∈ G) :
    ContinuousAt (fun p : BoundedHolomorphic G × V => fderiv ℂ p.1.function p.2) (a,z) := by
  let := FiniteDimensional.proper ℂ V
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  have ht := (Preparation.holomorphic_locally_uniform_limit_fderiv G.isOpen
    (fun n => (u n).1.analytic.differentiableOn) (uniform hu.fst_nhds)).2
  exact diagonal hz (a.analytic _ hz).fderiv.continuousAt ht hu.snd_nhds

omit [FiniteDimensional ℂ V] in
theorem perturb (a b : BoundedHolomorphic G) (c : ℂ) (hz : z ∈ G) :
    (a + c • b).function z = a.function z + c * b.function z := by
  simp [function,extend,hz]

omit [FiniteDimensional ℂ V] in
theorem perturb_deriv (a b : BoundedHolomorphic G) (c : ℂ) (hz : z ∈ G) :
    fderiv ℂ (a + c • b).function z = fderiv ℂ a.function z + c • fderiv ℂ b.function z := by
  have he : (a + c • b).function =ᶠ[𝓝 z] (fun y => a.function y + c • b.function y) := by
    filter_upwards [G.isOpen.mem_nhds hz] with y hy using perturb a b c hy
  rw [he.fderiv_eq, fderiv_fun_add (a.analytic _ hz).differentiableAt
    (show DifferentiableAt ℂ (fun y => c • b.function y) z from
      (b.analytic _ hz).differentiableAt.const_smul c),
    fderiv_fun_const_smul (b.analytic _ hz).differentiableAt]

end BoundedHolomorphic

end Oka.Stein
