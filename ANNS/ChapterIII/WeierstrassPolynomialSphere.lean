module

public import ANNS.ChapterIII.WeierstrassPolynomialBasic
public import ANNS.ChapterIII.WeierstrassInduction

/-! # A bounded algebraic model of real coordinate space

Intersect each ray through (x,1) with the sphere given by
∑ yᵢ² + t² = t. Division by the last coordinate gives a continuous
inverse on the part with positive last coordinate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Topology Metric
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

theorem rational_sphere (k : ℕ) :
    ∃ (P : Space k → ℝ) (K : Set (Space k)) (i : Base k → Space k),
      IsRealPolynomial P ∧ IsCompact K ∧ {x | P x = 0} ⊆ K ∧ IsEmbedding i ∧
      Set.range i = {x | P x = 0} ∩ {x | 0 < x.2} ∧
      ∀ x, 0 < (i x).2 ∧ (i x).1 = (i x).2 • x := by
  let Q (x : Base k) := ∑ j, (x j) ^ 2
  let P (p : Space k) := Q p.1 + p.2 ^ 2 - p.2
  have hQ : IsRealPolynomial Q :=
    IsRealPolynomial.sum Finset.univ (f := fun j (x : Base k) => (x j) ^ 2)
      (fun j _ => (IsRealPolynomial.linear (ContinuousLinearMap.proj j : Base k →L[ℝ] ℝ)).pow 2)
  have hP : IsRealPolynomial P := by
    have h₁ : IsRealPolynomial (fun p : Space k => Q p.1) :=
      hQ.comp (ContinuousLinearMap.fst ℝ (Base k) ℝ)
    have h₂ : IsRealPolynomial (fun p : Space k => p.2) :=
      IsRealPolynomial.linear (ContinuousLinearMap.snd ℝ (Base k) ℝ)
    simpa only [P,sub_eq_add_neg,neg_one_mul] using
      (h₁.add (h₂.pow 2)).add ((IsRealPolynomial.const (-1)).mul h₂)
  have hq (x : Base k) : 0 ≤ Q x := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  let K := closedBall (0 : Base k) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hk : {p | P p = 0} ⊆ K := by
    intro p hp
    change Q p.1 + p.2 ^ 2 - p.2 = 0 at hp
    have h₀ : 0 ≤ p.2 := by linarith only [hp,hq p.1,sq_nonneg p.2]
    have h₁ : p.2 ≤ 1 := by nlinarith only [hp,hq p.1,sq_nonneg (p.2 - 1)]
    have h₂ : Q p.1 ≤ 1 := by linarith only [hp,h₁,sq_nonneg p.2]
    refine ⟨?_,h₀,h₁⟩
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have hj : (p.1 j) ^ 2 ≤ Q p.1 :=
      Finset.single_le_sum (f := fun l => (p.1 l) ^ 2)
        (fun l _ => sq_nonneg (p.1 l)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · nlinarith only [hj,h₂,sq_nonneg (p.1 j + 1)]
    nlinarith only [hj,h₂,sq_nonneg (p.1 j - 1)]
  let d (x : Base k) := 1 / (1 + Q x)
  have hd (x : Base k) : 0 < 1 + Q x := add_pos_of_pos_of_nonneg one_pos (hq x)
  have hpos (x : Base k) : 0 < d x := one_div_pos.mpr (hd x)
  have hdc : Continuous d :=
    continuous_const.div (continuous_const.add hQ.continuous) (fun x => (hd x).ne')
  let i (x : Base k) : Space k := (d x • x,d x)
  have hi : Continuous i := (hdc.smul continuous_id).prodMk hdc
  have he : IsEmbedding i := by
    let T := {p : Space k | 0 < p.2}
    let j (x : Base k) : T := ⟨i x,hpos x⟩
    let q (p : T) : Base k := p.val.2⁻¹ • p.val.1
    have hj : Continuous j := hi.subtype_mk (fun x => (show i x ∈ T from hpos x))
    have hv : Continuous (fun p : T => p.val) := continuous_subtypeVal
    have hq' : Continuous q :=
      (hv.snd.inv₀ (fun p => (show 0 < p.val.2 from p.property).ne')).smul hv.fst
    have hl : Function.LeftInverse q j := fun x => inv_smul_smul₀ (hpos x).ne' x
    exact IsEmbedding.subtypeVal.comp (hl.isEmbedding hq' hj)
  have hr (x : Base k) (t : ℝ) (ht : 0 < t) : P (t • x,t) = 0 ↔ t = d x := by
    have hm : Q (t • x) = t ^ 2 * Q x := by
      simp only [Q,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    have hs : P (t • x,t) = t * (t * (1 + Q x) - 1) := by
      change Q (t • x) + t ^ 2 - t = _
      rw [hm]
      ring
    rw [hs,mul_eq_zero,or_iff_right ht.ne',sub_eq_zero]
    exact (eq_div_iff (hd x).ne').symm
  refine ⟨P,K,i,hP,hc,hk,he,?_,fun x => ⟨hpos x,rfl⟩⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨(hr x _ (hpos x)).mpr rfl,hpos x⟩
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  change 0 < t at ht
  let x := t⁻¹ • y
  have hx : t • x = y := smul_inv_smul₀ ht.ne' y
  have hd' : t = d x := (hr x t ht).mp (by rw [hx]; exact hy)
  refine ⟨x,?_⟩
  change (d x • x,d x) = (y,t)
  rw [← hd',hx]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
