module

public import ANNS.ChapterII.CauchyOperator
public import ANNS.ChapterII.LocallyConstantScalars
public import Mathlib.Analysis.Complex.Conformal

/-! # ANNS Exercise II.1. The local solution and Cauchy–Riemann equations -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

theorem primitive {s : Set ℂ} (hs : IsOpen s) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g s)
    {x : ℂ} (hx : x ∈ s) : ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ barred f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : tsupport b ⊆ s := b.tsupport_eq ▸ he
  have h : ContDiff ℝ ∞ ((b : ℂ → ℝ) • g) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport b
    · exact (b.contDiff.contDiffOn.smul hg).contDiffAt (hs.mem_nhds (hb hy))
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport (b : ℂ → ℝ)) |>.mem_nhds hy]
      with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨P ((b : ℂ → ℝ) • g),P_smooth h b.hasCompactSupport.smul_right,?_⟩
  rw [P_rightInverse h b.hasCompactSupport.smul_right]
  filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)] with z hz
  simp [hz]

theorem holomorphic_iff {f : ℂ → ℂ} {x : ℂ} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ barred f x = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real,and_iff_right h,smul_eq_mul]
  simp only [barred,D,mul_eq_zero,inv_eq_zero,OfNat.ofNat_ne_zero,false_or]
  constructor
  · intro he
    rw [he,← mul_assoc,Complex.I_mul_I]
    ring
  · intro he
    linear_combination - Complex.I * he + (fderiv ℝ f x Complex.I) * Complex.I_sq

theorem barred_smooth {s : Set ℂ} (hs : IsOpen s) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (barred g) s := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by simp)
  exact contDiffOn_const.mul ((h.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (h.clm_apply contDiffOn_const)))

end PlaneDolbeault

end ANNS.ChapterII
