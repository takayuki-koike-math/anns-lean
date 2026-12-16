module

public import Oka.Numerator
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! An analytic branch equation and a Bézout identity with holomorphic coefficients. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ}

/-- Functions on the base that are analytic at p. Evaluation is defined everywhere. -/
def analyticRing (p : V) : Subring (V → ℂ) where
  carrier := {f | AnalyticAt ℂ f p}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' hf hg := AnalyticAt.add hf hg
  mul_mem' hf hg := AnalyticAt.mul hf hg
  neg_mem' hf := AnalyticAt.neg hf

def atPoint (p x : V) : analyticRing p →+* ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def form (c : Fin (n+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    Polynomial (analyticRing p) := ofFn (n+1) (fun i => ⟨c i,hc i⟩)

theorem form_map (hc : ∀ i, AnalyticAt ℂ (c i) p) (x : V) :
    (form c hc).map (atPoint p x) = family c x := by
  ext i
  rw [coeff_map]
  unfold form family word
  by_cases hi : i < n+1
  · rw [ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
      map_zero]

theorem mapped_analytic (P : Polynomial (analyticRing p)) (y : ℂ) :
    AnalyticAt ℂ (fun z : V × ℂ => (P.map (atPoint p z.1)).eval z.2) (p,y) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_mul,eval_C,eval_pow,eval_X]
    exact ((show AnalyticAt ℂ a.val p from a.property).comp_of_eq analyticAt_fst rfl).mul
      (analyticAt_snd.pow _)

def vertical (c : Fin (n+1) → V → ℂ) (z : V × ℂ) : ℂ :=
  (derivative (family c z.1)).eval z.2

theorem vertical_analytic (hc : ∀ i, AnalyticAt ℂ (c i) p) (y : ℂ) :
    AnalyticAt ℂ (vertical c) (p,y) := by
  unfold vertical
  simpa only [← derivative_map,form_map] using mapped_analytic (derivative (form c hc)) y

/-- The resultant of P and its vertical derivative, with fixed size. -/
def branch (c : Fin (n+1) → V → ℂ) (x : V) : ℂ :=
  resultant (family c x) (derivative (family c x)) n (n-1)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem branch_ne (ht : ∀ x, c (Fin.last n) x = 1) (x : V) :
    branch c x ≠ 0 ↔ (family c x).Separable := by
  obtain ⟨hm,hd⟩ := family_monic ht x
  have he := isUnit_resultant_iff_isCoprime (g := derivative (family c x)) hm
  rw [isUnit_iff_ne_zero,natDegree_derivative,hd] at he
  exact he

theorem branch_map (hc : ∀ i, AnalyticAt ℂ (c i) p) (x : V) :
    atPoint p x (resultant (form c hc) (derivative (form c hc)) n (n-1)) = branch c x := by
  rw [← resultant_map_map,← derivative_map,form_map]
  rfl

theorem branch_analytic (hc : ∀ i, AnalyticAt ℂ (c i) p) : AnalyticAt ℂ (branch c) p := by
  let b := resultant (form c hc) (derivative (form c hc)) n (n-1)
  exact (show AnalyticAt ℂ b.val p from b.property).congr (Eventually.of_forall (branch_map hc))

theorem bezout (hn : 0 < n) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    ∃ Q : Polynomial (analyticRing p), ∀ x y, polynomialFamily c (x,y) = 0 →
      vertical c (x,y) * (Q.map (atPoint p x)).eval y = branch c x := by
  let P := form c hc
  have hd : P.natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  obtain ⟨A,Q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) hd
    ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd 1)) (Or.inl hn.ne')
  refine ⟨Q,fun x y hy => ?_⟩
  have h := congrArg (fun R : Polynomial (analyticRing p) => (R.map (atPoint p x)).eval y) he
  change (family c x).eval y = 0 at hy
  simp only [P,Polynomial.map_add,Polynomial.map_mul,map_C,← derivative_map,form_map,
    eval_add,eval_mul,eval_C,branch_map,hy,zero_mul,zero_add] at h
  exact h

end Oka.Weak
