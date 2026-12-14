module

public import ANNS.ChapterI.CircleDerivativeInverse
public import ANNS.ChapterI.CircleSmoothCriterion
public import ANNS.ChapterI.EllipticEstimateCore

/-! # Elliptic estimates and regularity for powers of the circle derivative

For D^m with m positive all analytic inputs are proved: the a priori
estimate, closed dense realization, finite-dimensional kernel and regularity
of any Sobolev solution with smooth right-hand side. These are circle cases
of I.8.29–31, not assertions of the general manifold elliptic theorems.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def constantVector (k : ℕ) (c : ℂ) : Space k :=
  (normalizedEquiv k).symm (lp.single 2 0 c)

theorem constantVector_coefficient (k : ℕ) (c : ℂ) (n : ℤ) :
    coefficient k (constantVector k c) n=if n=0 then c else 0 := by
  simp only [coefficient,constantVector,LinearIsometryEquiv.apply_symm_apply,lp.coeFn_single]
  by_cases hn : n=0
  · simp [hn,rootWeight_zero]
  · simp [hn]

theorem derivative_regular (k m : ℕ) (u : Space (k+m)) (f : smoothCircle)
    (h : derivative k m u=smoothFourierLM k f) :
    ∃ g : smoothCircle,smoothFourierLM (k+m) g=u ∧ smoothDerivative m g=f := by
  have hn (n : ℤ) : ((n : ℂ)*Complex.I)^m*coefficient (k+m) u n=fourierCoeff f.val n := by
    have H := congrArg (fun v : Space k ↦ coefficient k v n) h
    simpa only [derivative_coefficient,smoothFourierLM_coefficient] using H
  have hall : ∀ l : ℕ,∃ v : Space l,coefficient l v=coefficient (k+m) u := by
    intro l
    let v := inverseDerivative l m (smoothFourierLM l f)+constantVector (l+m) (coefficient (k+m) u 0)
    refine ⟨lower (Nat.le_add_right l m) v,?_⟩
    rw [lower_coefficient]
    funext n
    simp only [v,coefficient_add,inverseDerivative_coefficient,smoothFourierLM_coefficient,constantVector_coefficient]
    by_cases hn0 : n=0
    · simp [hn0]
    · simp only [ite_eq_right hn0,add_zero]
      rw [← hn n]
      exact mul_div_cancel_left₀ _ (pow_ne_zero m (mul_ne_zero (by exact_mod_cast hn0) Complex.I_ne_zero))
  obtain ⟨g,hg⟩ := smooth_of_all_sobolev u hall
  refine ⟨g,hg,?_⟩
  apply smoothFourierLM_injective k
  rw [← derivative_smooth,hg,h]

theorem derivative_gain (k l m : ℕ) (u : Space (k+m)) (v : Space l)
    (h : ∀ n : ℤ,((n : ℂ)*Complex.I)^m*coefficient (k+m) u n=coefficient l v n) :
    ∃ w : Space (l+m),coefficient (l+m) w=coefficient (k+m) u := by
  refine ⟨inverseDerivative l m v+constantVector (l+m) (coefficient (k+m) u 0),?_⟩
  funext n
  rw [coefficient_add,inverseDerivative_coefficient,constantVector_coefficient]
  by_cases hn : n=0
  · simp [hn]
  · simp only [ite_eq_right hn,add_zero]
    rw [← h n]
    exact mul_div_cancel_left₀ _ (pow_ne_zero m (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero))

def derivativeRealization (k m : ℕ) : Operator.Map (Space k) (Space k) :=
  EllipticEstimate.realization (lower (Nat.le_add_right k m)) (derivative k m)

theorem derivativeRealization_closed (k m : ℕ) : (derivativeRealization k m).IsClosed :=
  EllipticEstimate.realization_closed _ _ (lower_injective _) (by positivity)
    (derivative_apriori k m)

theorem derivative_kernel_finite (k : ℕ) {m : ℕ} (hm : 0 < m) :
    FiniteDimensional ℂ (derivative k m).ker :=
  EllipticEstimate.finiteDimensional_kernel _ _ (lower_compact (Nat.lt_add_of_pos_right hm))
    (by positivity) (derivative_apriori k m)

end ANNS.CircleSobolev
