module

public import ANNSUedaBridge.PrimitiveComparison

/-! # ANNS IV.3.5–9. The exponential condition in IV.3.6 and the metric comparison in IV.3.9 -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Best
variable {A G : ℕ → Type*}

/-- Exponential growth in positive degrees only. -/
def Exponential (u : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → u n ≤ a * b ^ n

theorem exponential_of_le {x y : ℕ → ℝ} {d : ℝ}
    (hd : 0 < d) (e : ∀ n, 1 ≤ n → y n ≤ d^n * x n)
    (h : Exponential x) : Exponential y := by
  obtain ⟨a,b,f,g,r⟩ := h
  refine ⟨a,d*b,f,mul_pos hd g,fun n hn => (e n hn).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (r n hn) (pow_pos hd n).le).trans_eq
    (by rw [mul_pow]; ring)

variable (P : ∀ n,Problem (A n) (G n))
def constants (P : ∀ n,Problem (A n) (G n)) (n : ℕ) : ℝ := (P n).C
def UniformEstimate (P : ∀ n,Problem (A n) (G n)) : Prop :=
  ∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ n → (P n).Bound (a * b ^ n)

theorem constants_of_estimate (t : UniformEstimate P) : Exponential (constants P) := by
  obtain ⟨a,b,f,g,r⟩ := t
  refine ⟨max 1 a,max 1 b,zero_lt_one.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),fun n hn => ?_⟩
  refine ((P n).bound_C (mul_pos f (pow_pos g n)).le (r n hn)).trans ?_
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_pow₀ (le_max_left _ _))) (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ g.le (le_max_right _ _) _) (pow_pos g _).le
      (zero_le_one.trans (le_max_left _ _)))

theorem growth_iff (h : ∀ n, 1 ≤ n → (P n).FiniteCost) :
    Exponential (constants P) ↔ UniformEstimate P := by
  refine ⟨?_,constants_of_estimate P⟩
  rintro ⟨a,b,f,g,r⟩
  refine ⟨2*a,b,mul_pos two_pos f,g,fun n hn => ?_⟩
  intro z hz
  obtain ⟨x,q,u⟩ := (P n).lemma_3_5 (h n hn) z hz
  refine ⟨x,q,u.trans (mul_le_mul_of_nonneg_right ?_ ((P n).target_nonneg z hz))⟩
  rw [mul_assoc (2:ℝ) a]
  exact mul_le_mul_of_nonneg_left (r n hn) zero_le_two

variable {P} {Q : ∀ n,Problem (A n) (G n)} {D : ℝ}
theorem metric_bound (h : 1 ≤ D)
    (d : ∀ n, 1 ≤ n → (P n).Comparison (Q n) (Real.sqrt D ^ n))
    (p : ∀ n, 1 ≤ n → (P n).FiniteCost) (n : ℕ) (hn : 1 ≤ n) :
    constants Q n ≤ D ^ n * constants P n := by
  have t := (d n hn).constant_le (p n hn)
  rwa [← pow_mul,mul_comm n, pow_mul, Real.sq_sqrt (zero_le_one.trans h)] at t

theorem remark_3_9 (h : 1 ≤ D)
    (d : ∀ n, 1 ≤ n → (P n).Comparison (Q n) (Real.sqrt D ^ n))
    (e : ∀ n, 1 ≤ n → (Q n).Comparison (P n) (Real.sqrt D ^ n))
    (p : ∀ n, 1 ≤ n → (P n).FiniteCost) :
    Exponential (constants P) ↔ Exponential (constants Q) :=
  ⟨exponential_of_le (zero_lt_one.trans_le h) (metric_bound h d p),
    exponential_of_le (zero_lt_one.trans_le h)
      (metric_bound h e (fun n hn => (d n hn).finite (p n hn)))⟩

end Best
end
end ANNS.ChapterIV.JetTopology
