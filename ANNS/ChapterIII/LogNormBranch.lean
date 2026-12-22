module

public import ANNS.ChapterIII.RealPluriharmonicSplit

/-! # ANNS III.2.78. The local logarithm at every nonzero point, including the principal branch cut. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Punctured

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {x y z c : ℂ} {f g h : ℂ → ℂ}

def domain : Set ℂ := {z | z ≠ 0}

theorem open_domain : IsOpen domain := isOpen_ne_fun continuous_id continuous_const

def logNorm (z : ℂ) : ℂ := (Real.log ‖z‖ : ℂ)

def branch (x z : ℂ) : ℂ := log (z / x) + log x

theorem branch_exp (hx : x ∈ domain) (hz : z ∈ domain) : exp (branch x z) = z := by
  rw [branch,exp_add,exp_log (div_ne_zero hz hx),exp_log hx,div_mul_cancel₀ _ hx]

theorem branch_real (hx : x ∈ domain) (hz : z ∈ domain) :
    Real.log ‖z‖ = (branch x z).re := by
  simpa only [norm_exp,Real.log_exp] using
    congrArg (fun a : ℂ ↦ Real.log ‖a‖) (branch_exp hx hz).symm

theorem branch_analytic (hx : x ∈ domain) : AnalyticAt ℂ (branch x) x :=
  ((show AnalyticAt ℂ (fun w ↦ w / x) x from analyticAt_id.div_const).clog (by simpa only [id_eq,div_self hx] using one_mem_slitPlane)).add
    analyticAt_const

theorem branch_deriv (hx : x ∈ domain) : HasDerivAt (branch x) x⁻¹ x := by
  have h : x / x ∈ slitPlane := by rw [div_self hx]; exact one_mem_slitPlane
  have hd := (((hasDerivAt_id' x).div_const x).clog h).add_const (log x)
  rw [div_self hx,div_one,one_div] at hd
  exact hd

theorem branch_near (hx : x ∈ domain) :
    ∃ W : Set ℂ, x ∈ W ∧ IsOpen W ∧ AnalyticOnNhd ℂ (branch x) W ∧
      ∀ z ∈ W, Real.log ‖z‖ = (branch x z).re := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    ((branch_analytic hx).eventually_analyticAt.and (open_domain.mem_nhds hx))
  exact ⟨_,mem_ball_self hr,isOpen_ball,fun _ hz ↦ (he hz).1,fun _ hz ↦ branch_real hx (he hz).2⟩

theorem logNorm_pluri : On domain logNorm := by
  intro x hx
  obtain ⟨W,hw,ho,ha,he⟩ := branch_near hx
  have hh : RealPart W (fun z ↦ Real.log ‖z‖) := ⟨_,ha,he⟩
  exact hh.splits.onSet ho x hw

end ANNS.ChapterIII.Pluriharmonic.Punctured
