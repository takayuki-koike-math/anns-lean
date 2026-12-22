module

public import ANNS.ChapterIII.KazamaDivision

/-! # ANNS III.2.198 and 200. Solving the rotation difference in smaller discs and on the whole plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

theorem scalar_eq (h : Nonresonant u) (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    part u f n (u*z) - part u f n z =
      taylorCoeff f n * z^n - (if n = 0 then f 0 else 0) := by
  by_cases hn : n = 0
  · simp [hn,part,taylorCoeff]
  have m := sub_ne_zero.mpr (h n (Nat.pos_of_ne_zero hn))
  rw [ite_eq_right hn,sub_zero,part,part,mul_pow]
  calc
    _ = taylorCoeff f n / (u^n-1) * (u^n-1) * z^n := by ring
    _ = _ := by rw [div_mul_cancel₀ _ m]

theorem solve (h : Loss u C r) (hu : ‖u‖ = 1) (hf : DifferentiableOn ℂ f (ball 0 R))
    (p : 0 < s) (w : r*s < R) (hz : ‖z‖ < s) :
    solution u f (u*z) - solution u f z = f z - f 0 := by
  have hn := (normal h hf p w).summableUniformlyOn
  have hz' : ‖u*z‖ < s := by rwa [norm_mul,hu,one_mul]
  have j : s < R := (lt_mul_of_one_lt_left p h.2.1).trans w
  have t := (hn.summable (mem_ball_zero_iff.mpr hz')).hasSum.sub
    (hn.summable (mem_ball_zero_iff.mpr hz)).hasSum
  have e := (taylor_sum hf (mem_ball_zero_iff.mpr (hz.trans j))).sub (hasSum_ite_eq (0:ℕ) (f 0))
  exact t.unique (e.congr_fun (fun n => scalar_eq h.regular f z n))

theorem disc_solution (d : Bound u) (hu : ‖u‖ = 1)
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ∃ s : ℝ, 0 < s ∧ s < R ∧ AnalyticOnNhd ℂ (solution u f) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, solution u f (u*z) - solution u f z = f z - f 0 := by
  obtain ⟨C,r,h⟩ := loss d
  have hr := zero_lt_one.trans h.2.1
  let s := R / (r+1)
  have p : 0 < s := by unfold s;positivity
  have w : r*s < R := by
    have t : (r+1)*s = R := mul_div_cancel₀ R (by positivity : r+1 ≠ 0)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (lt_add_one _) p) t
  refine ⟨s,p,(lt_mul_of_one_lt_left p h.2.1).trans w,analytic_solution h hf p w,?_⟩
  exact fun _ hz => solve h hu hf p w (mem_ball_zero_iff.mp hz)

theorem entire_solution (d : Bound u) (hu : ‖u‖ = 1) (hf : Entire f) :
    Entire (solution u f) ∧ ∀ z,solution u f (u*z) - solution u f z = f z - f 0 := by
  obtain ⟨C,r,h⟩ := loss d
  have m (z : ℂ) : AnalyticAt ℂ (solution u f) z ∧
      solution u f (u*z) - solution u f z = f z - f 0 := by
    let s := ‖z‖+1
    have p : 0 < s := by unfold s;positivity
    have hz : ‖z‖ < s := lt_add_one _
    have a : DifferentiableOn ℂ f (ball 0 (r*s+1)) :=
      fun y _ => (hf y).differentiableAt.differentiableWithinAt
    exact ⟨analytic_solution h a p (lt_add_one _) z (mem_ball_zero_iff.mpr hz),
      solve h hu a p (lt_add_one _) hz⟩
  exact ⟨fun z => (m z).1,fun z => (m z).2⟩

end ANNS.ChapterIII.Kazama

