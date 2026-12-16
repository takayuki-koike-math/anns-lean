module

public import Oka.Bounded
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniformly contracting equations on analytic families. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {J : Type} [Fintype J] {U : Set V}

def Hol (U : Set V) (f : J → V → ℂ) := ∀ j, AnalyticOnNhd ℂ (f j) U

def Bdd (U : Set V) (f : J → V → ℂ) (M : ℝ) := ∀ j, ∀ x ∈ U, ‖f j x‖ ≤ M

theorem picard (ho : IsOpen U) (T : (J → V → ℂ) → J → V → ℂ)
    (hh : ∀ f, Hol U f → Hol U (T f))
    (hb : ∃ C, 0 ≤ C ∧ Bdd U (T 0) C)
    (hl : ∀ f g M, Hol U f → Hol U g → 0 ≤ M → Bdd U (f - g) M →
      Bdd U (T f - T g) (M / 2)) :
    ∃ b : J → V → ℂ, Hol U b ∧ ∀ j, EqOn (b j) (T b j) U := by
  obtain ⟨C,hC,ht⟩ := hb
  let u := fun n : ℕ => T^[n] 0
  have h0 : u 0 = 0 := rfl
  have hu (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' T n 0
  have ha (n : ℕ) : Hol U (u n) := by
    induction n with
    | zero => exact fun _ => analyticOnNhd_const
    | succ n ih => rw [hu]; exact hh _ ih
  let d := fun n : ℕ => u (n+1) - u n
  have hm (n : ℕ) : Bdd U (d n) (C * (1/2:ℝ)^n) := by
    induction n with
    | zero => simpa only [d,hu,h0,sub_zero,pow_zero,mul_one] using ht
    | succ n ih =>
      dsimp only [d]
      have he := hl _ _ _ (ha (n+1)) (ha n) (by positivity) ih
      rw [← hu,← hu] at he
      rwa [pow_succ,← mul_assoc,mul_one_div]
  let b := fun j x => ∑' n, d n j x
  have hlim (j : J) : TendstoUniformlyOn (fun n => u n j) (b j) atTop U := by
    have he : (fun N x => ∑ n ∈ Finset.range N, d n j x) = fun n => u n j := by
      funext N x
      simpa only [d,Pi.sub_apply,h0,Pi.zero_apply,sub_zero] using Finset.sum_range_sub (fun n => u n j x) N
    have ht' := tendstoUniformlyOn_tsum_nat (f := fun n => d n j)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C)
      (fun n => hm n j)
    rwa [he] at ht'
  let := FiniteDimensional.proper ℂ V
  have hhol : Hol U b := by
    intro j
    apply Cauchy.analyticOnNhd_of_differentiableOn ho
    exact (Preparation.holomorphic_locally_uniform_limit_fderiv ho
      (fun n => (ha n j).differentiableOn) (hlim j).tendstoLocallyUniformlyOn).1
  refine ⟨b,hhol,fun j x hx => ?_⟩
  have ht1 : Tendsto (fun n => T (u n) j x) atTop (𝓝 (b j x)) := by
    simpa only [Function.comp_def,hu] using ((hlim j).tendsto_at hx).comp
      (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n => T (u n) j x) atTop (𝓝 (T b j x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp
      (hlim i) ε hε)] with n hn
    have h' := hl b (u n) ε hhol (ha n) hε.le (fun i y hy => by
      simpa only [Pi.sub_apply,← dist_eq_norm] using (hn i y hy).le)
    rw [dist_comm,dist_eq_norm]
    exact (h' j x hx).trans_lt (half_lt_self hε)
  exact tendsto_nhds_unique ht1 ht2

end Oka.Cartan
