module

public import ANNS.ChapterIII.FriedrichsInequality

/-! # ANNS III.2.107. Weak adjoint data detect no defect in the limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    {d : D → E} {a : D → J → I → Factor E}
    {u y : I → Lp ℂ 2 μ} {w v : J → Lp ℂ 2 μ}


theorem vanishing_with_kernel
    (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K) (hn : ∫ t,K t ∂μ = 1)
    {U : ℕ → I → Lp ℂ 2 μ} {V : ℕ → J → Lp ℂ 2 μ}
    (h : ∀ n, System d a (U n) (V n) w y)
    (ht : ∀ i, Tendsto (fun n ↦ U n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ j,⟪V n j,w j⟫_ℂ) atTop (𝓝 0) := by
  let c (k : D) (j : J) (i : I) := moment μ (dk K (d k)) * ((a k j i).lip : ℝ)
  have he : Tendsto (fun n ↦ ∑ k, ∑ j, ∑ i, c k j i * ‖U n i‖ * ‖w j‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero,zero_mul,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k ↦ fun _ ↦ tendsto_finsetSum Finset.univ
        (fun j ↦ fun _ ↦ tendsto_finsetSum Finset.univ fun i _ ↦
          (((ht i).norm.const_mul (c k j i)).mul_const ‖w j‖)))
  have hy : Tendsto (fun n ↦ ∑ i,⟪U n i,y i⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_left,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ ↦
        (ht i).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y i)))
  have hl : Tendsto (fun n ↦ (∑ j,⟪V n j,w j⟫_ℂ) - ∑ i,⟪U n i,y i⟫_ℂ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (h n).bound hK hs hn) he
  simpa only [sub_add_cancel,zero_add] using hl.add hy

end ANNS.ChapterIII.Friedrichs
