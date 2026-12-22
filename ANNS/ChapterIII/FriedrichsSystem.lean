module

public import ANNS.ChapterIII.WeakTranslationSums
public import ANNS.ChapterIII.FriedrichsCoefficient

/-! # ANNS III.2.107. The weak equations for a first-order system and its adjoint -/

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


/-- Principal part of the two weak equations after the zeroth-order terms
have been moved to the left. The real directions need not be independent. -/
structure System (d : D → E) (a : D → J → I → Factor E)
    (u : I → Lp ℂ 2 μ) (v : J → Lp ℂ 2 μ) (w : J → Lp ℂ 2 μ)
    (y : I → Lp ℂ 2 μ) : Prop where
  forward : ∀ j, Div d (v j) fun k ↦ -(∑ i, (a k j i).bar.act (u i))
  backward : ∀ i, Div d (y i) fun k ↦ ∑ j, (a k j i).act (w j)

theorem System.identity (h : System d a u v w y)
    (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K) (ε : ℝ) :
    (ε : ℂ) * ((∑ j, avg K ε (v j) (w j)) - (∑ i,avg K ε (u i) (y i))) =
      ∑ k, ∑ j, ∑ i, (avg (dk K (d k)) ε (u i) ((a k j i).act (w j)) -
        avg (dk K (d k)) ε ((a k j i).bar.act (u i)) (w j)) := by
  rw [mul_sub,sub_eq_add_neg,← neg_mul,add_comm,Finset.mul_sum,Finset.mul_sum]
  simp_rw [fun i ↦ (h.backward i).other hK hs ε (u i),
    fun j ↦ (h.forward j).averaged hK hs ε (w j),avg_neg_left,
    fun k ↦ avg_sum_left (ι := I) (μ := μ) (dk_continuous hK (d k)) (dk_support hs (d k)),
    fun k ↦ avg_sum_right (ι := J) (μ := μ) (dk_continuous hK (d k)) (dk_support hs (d k))]
  conv_lhs =>
    lhs
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_eq_add_neg,Finset.sum_sub_distrib]

end ANNS.ChapterIII.Friedrichs
