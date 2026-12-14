module

public import ANNS.ChapterI.OscillatoryJetCoefficients

/-! # Actual high derivatives have the polynomial expansion of I.8.26

The identity is exact for every complex parameter. Both the phase and
the section are ordinary smooth functions on an open set. No asymptotic
expansion, product rule, or principal-symbol conclusion is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology
open scoped ContDiff Classical

namespace ANNS.OscillatoryJet

theorem sum_shift_step (N : ℕ) (a b : ℕ → ℂ) (t : ℂ) (ha : a (N+1)=0) :
    (∑ j ∈ Finset.range (N+1),t^(j+1)*(a (j+1)+b j))+a 0=
      (∑ j ∈ Finset.range (N+1),t^j*a j)+t*∑ j ∈ Finset.range (N+1),t^j*b j := by
  have hA := Finset.sum_range_succ' (fun j ↦ t^j*a j) (N+1)
  rw [Finset.sum_range_succ,ha,mul_zero,add_zero,pow_zero,one_mul] at hA
  have hB : (∑ j ∈ Finset.range (N+1),t^(j+1)*b j)=t*∑ j ∈ Finset.range (N+1),t^j*b j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,hB,hA]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polynomialValue_cons_algebra (f s : E → ℂ) (v : E) (w : List E) (t : ℂ) (x : E) :
    polynomialValue f s (v::w) t x=
      (∑ j ∈ Finset.range (w.length+1),t^j*(fderiv ℝ (coefficient f s w j) x v))+
        t*(fderiv ℝ f x v)*polynomialValue f s w t x := by
  unfold polynomialValue
  rw [List.length_cons,Finset.sum_range_succ']
  simp only [coefficient,pow_zero,one_mul]
  rw [sum_shift_step w.length (fun j ↦ fderiv ℝ (coefficient f s w j) x v)
    (fun j ↦ fderiv ℝ f x v*coefficient f s w j x) t (by
      rw [coefficient_above f s w (Nat.lt_succ_self _)]
      simp only [Pi.zero_def,fderiv_const_apply,zero_apply])]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {U : Set E} (hU : IsOpen U) {f s : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hs : ContDiffOn ℝ ∞ s U)

include hU hf hs

theorem polynomialValue_derivative (w : List E) (t : ℂ) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (polynomialValue f s w t) x v=
      ∑ j ∈ Finset.range (w.length+1),t^j*(fderiv ℝ (coefficient f s w j) x v) := by
  have hd (j : ℕ) : DifferentiableAt ℝ (coefficient f s w j) x :=
    ((coefficient_smooth hU hf hs w j x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold polynomialValue
  rw [fderiv_fun_sum (fun j _ ↦ (hd j).const_mul (t^j)),sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hd j).hasFDerivAt.const_mul (t^j) |>.fderiv]
  rfl

theorem polynomialValue_cons (v : E) (w : List E) (t : ℂ) {x : E} (hx : x ∈ U) :
    polynomialValue f s (v::w) t x=
      fderiv ℝ (polynomialValue f s w t) x v+t*(fderiv ℝ f x v)*polynomialValue f s w t x := by
  rw [polynomialValue_cons_algebra,polynomialValue_derivative hU hf hs w t hx v]

theorem word_expansion (w : List E) (t : ℂ) :
    EqOn (SmoothPartials.word w (fun x ↦ Complex.exp (t*f x)*s x))
      (fun x ↦ Complex.exp (t*f x)*polynomialValue f s w t x) U := by
  induction w with
  | nil => intro x hx; rw [polynomialValue_nil]; rfl
  | cons v w ih =>
    intro x hx
    have he : SmoothPartials.word w (fun x ↦ Complex.exp (t*f x)*s x) =ᶠ[𝓝 x]
        (fun x ↦ Complex.exp (t*f x)*polynomialValue f s w t x) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    have hdf : DifferentiableAt ℝ f x := ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdp : DifferentiableAt ℝ (polynomialValue f s w t) x :=
      ((polynomialValue_smooth hU hf hs w t x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ _ x v=_
    rw [he.fderiv_eq]
    change (fderiv ℝ ((fun y ↦ Complex.exp (t*f y))*polynomialValue f s w t) x) v=_
    rw [((hdf.hasFDerivAt.const_mul t).cexp.mul hdp.hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    rw [polynomialValue_cons hU hf hs v w t hx]
    ring

theorem conjugated_word (w : List E) (t : ℂ) {x : E} (hx : x ∈ U) :
    Complex.exp (-t*f x)*SmoothPartials.word w (fun y ↦ Complex.exp (t*f y)*s y) x=
      polynomialValue f s w t x := by
  rw [word_expansion hU hf hs w t hx,← mul_assoc,← Complex.exp_add]
  simp only [neg_mul,neg_add_cancel,Complex.exp_zero,one_mul]

end ANNS.OscillatoryJet
