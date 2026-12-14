module

public import ANNS.ChapterI.PolynomialRouche

/-! # Exercise I.1(ii). Uniform stability on each root circle by compactness. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

theorem joint_eval :
    Continuous (fun u : (Fin n → ℂ) × ℂ ↦ (coefficientPolynomial u.1).val.eval u.2) := by
  have he (u : (Fin n → ℂ) × ℂ) : (coefficientPolynomial u.1).val.natDegree=n := by
    obtain ⟨z,hz⟩ := coefficients_surjective u.1
    rw [← hz,coefficientPolynomial_coefficients,rootPolynomial_natDegree]
  have he' (u : (Fin n → ℂ) × ℂ) := (eval_eq_sum_range (p:=(coefficientPolynomial u.1).val) u.2)
  simp_rw [he',he]
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul _ (continuous_snd.pow _)
  by_cases hi : i < n
  · exact (continuous_apply (⟨i,hi⟩ : Fin n) |>.comp continuous_fst).congr
      (fun u ↦ (coefficientPolynomial_coeff u.1 ⟨i,hi⟩).symm)
  · exact continuous_const.congr (fun u ↦
      ((coefficientPolynomial u.1).coeff_of_ge i (le_of_not_gt hi)).symm)

theorem stable_disk (z : Fin n → ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i,z i ∉ sphere a r) :
    ∀ᶠ b in 𝓝 (coefficients z),∀ w : Fin n → ℂ,coefficients w=b →
      diskCount z a r=diskCount w a r := by
  let Q (u : (Fin n → ℂ) × ℂ) := (rootPolynomial z).eval u.2
  have hQ : Continuous Q := (rootPolynomial z).continuous.comp continuous_snd
  let U := {u : (Fin n → ℂ) × ℂ | ‖(coefficientPolynomial u.1).val.eval u.2-Q u‖ < ‖Q u‖}
  have hU : IsOpen U := isOpen_lt (joint_eval.sub hQ).norm hQ.norm
  have h : {coefficients z} ×ˢ sphere a r ⊆ U := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    obtain rfl := mem_singleton_iff.mp hb
    change ‖(coefficientPolynomial _).val.eval x-(rootPolynomial z).eval x‖ <
      ‖(rootPolynomial z).eval x‖
    rw [coefficientPolynomial_coefficients,sub_self,norm_zero,norm_pos_iff,product_eq]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ sub_ne_zero.mpr (fun he ↦ hs i (he ▸ hx)))
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere a r) hU h
  filter_upwards [hV.mem_nhds (hv (mem_singleton _))] with b hb
  rintro w rfl
  apply rouche z w hr
  intro x hx
  have ht : ‖(coefficientPolynomial (coefficients w)).val.eval x-(rootPolynomial z).eval x‖ <
      ‖(rootPolynomial z).eval x‖ := hvw (show (coefficients w,x) ∈ V ×ˢ W from ⟨hb,hw hx⟩)
  rwa [coefficientPolynomial_coefficients] at ht

end ANNS.RootContinuity.Rouche
