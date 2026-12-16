module

public import Oka.CutEmbedding
public import Mathlib.Analysis.Complex.TaylorSeries

/-! Expansion in the last variable of a holomorphic function in an affine cylinder. Coefficients are entire in the remaining variables. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Cartan Metric
variable {I : Type} [Fintype I] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {F : V × ℂ → ℂ} {r : ℝ}



def vertical (F : V × ℂ → ℂ) (n : ℕ) (x : V × ℂ) :=
  iteratedDeriv n (fun z => F (x.1,z)) x.2

theorem analytic_vertical (h : AnalyticOnNhd ℂ F (tube V)) (n : ℕ) :
    AnalyticOnNhd ℂ (vertical F n) (tube V) := by
  induction n with
  | zero => intro p hp; unfold vertical; simp only [iteratedDeriv_zero]; exact h p hp
  | succ n ih =>
    let L := (ContinuousLinearMap.apply ℂ ℂ (E' := V × ℂ)) (0,1)
    intro p hp
    have hL := (L.analyticAt _).comp (ih p hp).fderiv
    apply hL.congr
    filter_upwards [(tube V).isOpen.mem_nhds hp] with y hy
    have h' := (ih y hy).differentiableAt.hasFDerivAt
    have e : HasDerivAt (fun z : ℂ => (y.1,z)) (0,1) y.2 :=
      (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2)
    change _ = iteratedDeriv (n+1) (fun z => F (y.1,z)) y.2
    rw [iteratedDeriv_succ]
    exact (h'.comp_hasDerivAt y.2 e).deriv.symm

def taylor (F : V × ℂ → ℂ) (n : ℕ) (v : V) :=
  (n.factorial : ℂ)⁻¹ * vertical F n (v,0)

theorem taylor_analytic (h : AnalyticOnNhd ℂ F (tube V)) (n : ℕ) (v : V) :
    AnalyticAt ℂ (taylor F n) v := by
  have hc : AnalyticAt ℂ (fun u : V => (u,(0:ℂ))) v :=
    analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul ((analytic_vertical h n _ (by change ‖(0:ℂ)‖ < 1; simp)).comp hc)

theorem diff_slice (h : AnalyticOnNhd ℂ F (tube V)) (v : V) :
    DifferentiableOn ℂ (fun z => F (v,z)) (ball (0:ℂ) 1) := by
  intro z hz
  have hc : AnalyticAt ℂ (fun w : ℂ => (v,w)) z :=
    analyticAt_const.prod analyticAt_id
  exact ((h (v,z) (show ‖z‖ < 1 from by simpa using hz)).comp_of_eq hc rfl).differentiableAt.differentiableWithinAt

theorem taylor_sum (h : AnalyticOnNhd ℂ F (tube V)) (v : V) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => z^n * taylor F n v) (F (v,z)) := by
  apply (Complex.hasSum_taylorSeries_on_ball (diff_slice h v)
    (show z ∈ ball (0:ℂ) 1 from by simpa using hz)).congr_fun
  intro n
  simp only [taylor,vertical,sub_zero,smul_eq_mul]
  ring

theorem taylor_bound (h : AnalyticOnNhd ℂ F (tube V)) (v : V) (hr : 0 < r) (hl : r < 1)
    {C : ℝ} (hb : ∀ z ∈ sphere (0:ℂ) r, ‖F (v,z)‖ ≤ C) (n : ℕ) :
    r^n * ‖taylor F n v‖ ≤ C := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ((diff_slice h v).diffContOnCl_ball (closedBall_subset_ball hl)) hb
  rw [taylor,norm_mul,norm_inv,Complex.norm_natCast]
  unfold vertical
  have hp : 0 < (n.factorial : ℝ) := by positivity
  field_simp
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos hr _)).mp he

end Oka.Grauert.Cut
