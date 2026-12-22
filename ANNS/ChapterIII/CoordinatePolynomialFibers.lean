module

public import ANNS.ChapterIII.FiniteLiftCounts
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Counting the fibers of a product of univariate complex polynomials -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace CoordinatePolynomial
open Polynomial

variable {q : ℂ[X]}

/-- Critical values are used only as a finite collection of tests. -/
def exceptional (q : ℂ[X]) : Finset ℂ :=
  q.derivative.roots.toFinset.image q.eval

theorem fiber_eq (hq : 0 < q.natDegree) (a : ℂ) :
    q.eval ⁻¹' {a} = ((q - C a).roots.toFinset : Set ℂ) := by
  have hh : q - C a ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [natDegree_sub_C]
    exact hq
  ext z
  change q.eval z = a ↔ z ∈ (q - C a).roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots hh,IsRoot,eval_sub,eval_C,sub_eq_zero]

theorem regular_count (hq : 0 < q.natDegree) {a : ℂ} (ha : a ∉ exceptional q) :
    (q.eval ⁻¹' {a}).ncard = q.natDegree := by
  have hn : (q - C a).roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! h
    have hd : IsRoot q.derivative z := by
      have h₁ := isRoot_iterate_derivative_of_lt_rootMultiplicity h
      simpa only [iterate_one,map_sub,derivative_C,sub_zero] using h₁
    have hr : IsRoot (q - C a) z :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity (lt_trans zero_lt_one h)
    rw [IsRoot,eval_sub,eval_C,sub_eq_zero] at hr
    exact ha (Finset.mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr
      ((mem_roots (derivative_ne_zero.mpr hq.ne')).mpr hd),hr⟩)
  rw [fiber_eq hq,Set.ncard_coe_finset,Multiset.toFinset_card_of_nodup hn,
    IsAlgClosed.card_roots_eq_natDegree,natDegree_sub_C]

theorem same_count (hq : 0 < q.natDegree) {a b : ℂ}
    (h : ∀ c ∈ exceptional q, a = c ↔ b = c) :
    (q.eval ⁻¹' {a}).ncard = (q.eval ⁻¹' {b}).ncard := by
  by_cases ha : a ∈ exceptional q
  · rw [(h a ha).mp rfl]
  have hb : b ∉ exceptional q := fun hb => ha ((h b hb).mpr rfl ▸ hb)
  exact (regular_count hq ha).trans (regular_count hq hb).symm

theorem open_eval (hq : 0 < q.natDegree) : IsOpenMap q.eval := by
  have h : AnalyticOnNhd ℂ q.eval univ := AnalyticOnNhd.eval_polynomial q
  rcases h.is_constant_or_isOpenMap with ⟨c,hc⟩|e
  · obtain ⟨x,hx⟩ := IsAlgClosed.eval_surjective hq.ne' 0
    obtain ⟨y,hy⟩ := IsAlgClosed.eval_surjective hq.ne' 1
    exact (zero_ne_one (hx.symm.trans (((hc x).trans (hc y).symm).trans hy))).elim
  exact e

variable {I : Type} {P : I → ℂ[X]}

def evalMap (P : I → ℂ[X]) (x : I → ℂ) (i : I) := (P i).eval (x i)

theorem proper (hp : ∀ i, 0 < (P i).natDegree) : IsProperMap (evalMap P) :=
  IsProperMap.pi_map (f := fun i => (P i).eval)
    (fun i => isProperMap_eval _ (natDegree_pos_iff_degree_pos.mp (hp i)))

theorem isOpen (hp : ∀ i, 0 < (P i).natDegree) : IsOpenMap (evalMap P) :=
  IsOpenMap.piMap (f := fun i => (P i).eval) (fun i => open_eval (hp i))
    (Filter.Eventually.of_forall fun i => IsAlgClosed.eval_surjective (hp i).ne')

def fiber (P : I → ℂ[X]) (y : I → ℂ) :
    ↥(evalMap P ⁻¹' {y}) ≃ (∀ i, ↥((P i).eval ⁻¹' {y i})) where
  toFun x i := ⟨x.val i,congrFun (show evalMap P x.val = y from x.property) i⟩
  invFun x := ⟨fun i => (x i).val,funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite [Finite I] (hp : ∀ i, 0 < (P i).natDegree) (y : I → ℂ) :
    (evalMap P ⁻¹' {y}).Finite := by
  have h (i : I) : ((P i).eval ⁻¹' {y i}).Finite := by
    rw [fiber_eq (hp i)]
    exact Finset.finite_toSet _
  let _ : ∀ i, Finite ↥((P i).eval ⁻¹' {y i}) := fun i => (h i).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (fiber P y).injective)

theorem count [Fintype I] (hp : ∀ i, 0 < (P i).natDegree) {y z : I → ℂ}
    (h : ∀ i, ∀ c ∈ exceptional (P i), y i = c ↔ z i = c) :
    (evalMap P ⁻¹' {y}).ncard = (evalMap P ⁻¹' {z}).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_congr (fiber P y),
    Nat.card_congr (fiber P z),Nat.card_pi,Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => same_count (hp i) (h i)

end CoordinatePolynomial
end ANNS.ChapterIII.Triangulations
