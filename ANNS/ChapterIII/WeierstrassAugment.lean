module

public import ANNS.ChapterIII.WeierstrassPresentation

/-! # An extra real root as a test for a selected height -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Polynomial ANNS.RootContinuity

variable {n : ℕ}

def augment (p : (Fin n → ℂ) × ℝ) (i : Fin (n+1)) : ℂ :=
  ((coefficientPolynomial p.1).val * (X - C (p.2 : ℂ))).coeff i.val

theorem augment_eq (p : (Fin n → ℂ) × ℝ) :
    (coefficientPolynomial (augment p)).val = (coefficientPolynomial p.1).val * (X - C (p.2 : ℂ)) := by
  have h : (coefficientPolynomial p.1).val.Monic ∧ (coefficientPolynomial p.1).val.natDegree = n := by
    obtain ⟨w,hw⟩ := coefficients_surjective p.1
    rw [← hw,coefficientPolynomial_coefficients]
    exact ⟨rootPolynomial_monic w,rootPolynomial_natDegree w⟩
  have he : ((coefficientPolynomial p.1).val * (X - C (p.2 : ℂ))).natDegree = n+1 := by
    rw [natDegree_mul h.1.ne_zero (monic_X_sub_C _).ne_zero,h.2,natDegree_X_sub_C]
  exact congrArg Subtype.val (monic_eq_of_lower_coeff _
    (Polynomial.MonicDegreeEq.mk _ (h.1.mul (monic_X_sub_C _)) he)
    (fun i => by rw [coefficientPolynomial_coeff]; rfl))

theorem analytic_augment (p : (Fin n → ℂ) × ℝ) (i : Fin (n+1)) :
    AnalyticAt ℝ (fun y => augment y i) p := by
  let A := (Fin n → ℂ) × ℝ
  have ha (j : ℕ) : AnalyticAt ℝ (fun y : A => (coefficientPolynomial y.1).val.coeff j) p := by
    by_cases hj : j < n
    · have eq (y : A) : (coefficientPolynomial y.1).val.coeff j = y.1 ⟨j,hj⟩ :=
        coefficientPolynomial_coeff _ ⟨j,hj⟩
      simp_rw [eq]
      exact ((ContinuousLinearMap.proj ⟨j,hj⟩ : (Fin n → ℂ) →L[ℝ] ℂ).analyticAt _).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ).analyticAt _)
    simp_rw [Polynomial.MonicDegreeEq.coeff_of_ge _ j (not_lt.mp hj)]
    exact analyticAt_const
  have hb (j : ℕ) : AnalyticAt ℝ (fun y : A => (X - C (y.2 : ℂ)).coeff j) p := by
    have hc : AnalyticAt ℝ (fun y : A => (y.2 : ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ).analyticAt _)
    simp only [coeff_sub,coeff_C]
    split_ifs
    · exact analyticAt_const.sub hc
    exact analyticAt_const
  simp only [augment,coeff_mul]
  refine Finset.analyticAt_fun_sum (𝕜 := ℝ) _ (f := fun ij : ℕ × ℕ => fun y : A =>
    (coefficientPolynomial y.1).val.coeff ij.1 * (X - C (y.2 : ℂ)).coeff ij.2)
    ?_
  intro ij _
  exact (ha ij.1).mul (hb ij.2)

theorem augment_heights (p : (Fin n → ℂ) × ℝ) (i : Fin n) :
    (∃ j, p.2 = heights (augment p) j) ∧ (∃ j, heights p.1 i = heights (augment p) j) := by
  have h (z : ℂ) (hz : (coefficientPolynomial (augment p)).val.eval z = 0) :
      ∃ j, z.re = heights (augment p) j := height_at_root (a := augment) (y := p) (z := z) hz
  constructor
  · apply h (p.2 : ℂ)
    rw [augment_eq,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero]
  apply h (byHeight p.1 i)
  have he := (eval_coefficients_zero (byHeight p.1) (byHeight p.1 i)).mpr ⟨i,rfl⟩
  rw [coefficients_byHeight] at he
  rw [augment_eq,eval_mul,he,zero_mul]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
