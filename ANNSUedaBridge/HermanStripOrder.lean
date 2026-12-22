module

public import ANNSUedaBridge.HermanStripFinite

/-! # ANNS III.3.11. Finite order modulo integer translation suffices for analytic conjugacy. -/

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
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem finite_coordinate (p : AnalyticOnNhd ℝ U univ) (hn : 0 < n)
    (e : ∀ x : ℝ, (U^n) x = x + n * U.translationNumber) :
    MeanLimit U (realMean U n) ∧ ∀ x, 0 < deriv (realMean U n) x := by
  have b : (0:ℝ) < n := by positivity
  refine ⟨⟨mean_zero _ _,mean_monotone _ _,mean_period _ hn,?_,?_⟩,?_⟩
  · exact fun x h => (finite_analytic p n x h).div analyticAt_const b.ne'
  · intro x
    rw [← sub_eq_iff_eq_add',mean_change,e,add_sub_cancel_left,mul_div_cancel_left₀ _ b.ne']
  · intro x
    change 0 < deriv (fun t => finiteSum U n t / (n:ℝ)) x
    rw [deriv_div_const]
    exact div_pos (finite_pos p hn x) b

theorem finite_conjugacy (p : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ)
    (hn : 0 < n) {m : ℤ} (e : ∀ x : ℝ, ((V:CircleDeg1Lift)^n) x = x + m) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  have l : (n:ℝ)*(V:CircleDeg1Lift).translationNumber = m := by
    rw [← translationNumber_pow]
    exact translationNumber_of_eq_add_int _ (e 0)
  obtain ⟨v,d⟩ := finite_coordinate p hn (fun x => by rw [l]; exact e x)
  exact v.to_conjugacy d

theorem MeanLimit.linearization (a : MeanLimit (V:CircleDeg1Lift) f)
    (p : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  by_cases h : Irrational (V:CircleDeg1Lift).translationNumber
  · exact a.linearizes h (fun x => (p x (mem_univ _)).differentiableAt)
  obtain ⟨q,t⟩ := exists_rat_of_not_irrational h
  exact finite_conjugacy p q.den_pos (a.rational t)

end Herman
end
end ANNS.ChapterIII.Dynamics
