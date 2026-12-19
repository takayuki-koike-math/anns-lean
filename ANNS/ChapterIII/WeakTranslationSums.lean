module

public import ANNS.ChapterIII.FriedrichsWeakEquation

/-! # ANNS III.2.107. Adding components and transferring the weak equation to the other argument -/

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


variable {ι : Type*} [Fintype ι] {d : ι → E} {u : Lp ℂ 2 μ} {U : ι → Lp ℂ 2 μ}

theorem Div.other (h : Div d u U) (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K)
    (ε : ℝ) (g : Lp ℂ 2 μ) :
    -(ε : ℂ) * avg K ε g u = ∑ i, avg (dk K (d i)) ε g (U i) := by
  simpa only [Complex.ofReal_neg,map_mul,map_neg,Complex.conj_ofReal,map_sum,avg_symm]
    using congrArg (starRingEnd ℂ) (h.averaged hK hs (-ε) g)

theorem avg_sum_left (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f : ι → Lp ℂ 2 μ) (g : Lp ℂ 2 μ) :
    avg K ε (∑ i,f i) g = ∑ i,avg K ε (f i) g := by
  simp only [avg,sum_inner,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ bracket_integrable hK hs ε (f i) g)]

theorem avg_sum_right (hK : Continuous K) (hs : HasCompactSupport K)
    (ε : ℝ) (f : Lp ℂ 2 μ) (g : ι → Lp ℂ 2 μ) :
    avg K ε f (∑ i,g i) = ∑ i,avg K ε f (g i) := by
  simp only [avg,map_sum,inner_sum,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ bracket_integrable hK hs ε f (g i))]

omit [FiniteDimensional ℝ E] in
theorem avg_neg_left (K : E → ℝ) (ε : ℝ) (f g : Lp ℂ 2 μ) :
    avg K ε (-f) g = -avg K ε f g := by
  simp only [avg,inner_neg_left,mul_neg,integral_neg]

end ANNS.ChapterIII.Friedrichs
