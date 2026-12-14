module

public import ANNS.ChapterI.TorusDifferentialAlgebra
public import Mathlib.MeasureTheory.Function.L2Space

/-! # I.8.38(iii): actual Haar L2 integration by parts on the torus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ComplexConjugate

namespace ANNS.TorusSmooth
open TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def toL2 (n : ℕ) : space n →ₗ[ℂ] TorusL2.Space n :=
  (ContinuousMap.toLp 2 (haar n) ℂ).toLinearMap.comp (space n).subtype

theorem toL2_apply {n : ℕ} (f : space n) :
    toL2 n f=ContinuousMap.toLp 2 (haar n) ℂ f.val := rfl

theorem inner_toL2 {n : ℕ} (f g : space n) :
    inner ℂ (toL2 n f) (toL2 n g)=∫ x,conj (f.val x)*g.val x ∂haar n := by
  rw [toL2_apply,toL2_apply,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [mul_comm]

theorem continuous_integrable {n : ℕ} {f : Torus n → ℂ} (hf : Continuous f) :
    Integrable f (haar n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem derivative_skew {n : ℕ} (v : Fin n → ℝ) (f g : space n) :
    inner ℂ (toL2 n (derivative v f)) (toL2 n g)=
      -inner ℂ (toL2 n f) (toL2 n (derivative v g)) := by
  have h := integral_derivative v (multiply (conjugate f) g)
  rw [derivative_multiply,derivative_conjugate] at h
  change (∫ x,conj ((derivative v f).val x)*g.val x+
    conj (f.val x)*(derivative v g).val x ∂haar n)=0 at h
  rw [integral_add (continuous_integrable (by fun_prop))
    (continuous_integrable (by fun_prop))] at h
  rw [inner_toL2,inner_toL2]
  exact eq_neg_of_add_eq_zero_left h

theorem derivative_energy {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    inner ℂ (toL2 n (-derivative v (derivative v f))) (toL2 n f)=
      inner ℂ (toL2 n (derivative v f)) (toL2 n (derivative v f)) := by
  rw [map_neg,inner_neg_left,derivative_skew,neg_neg]

end ANNS.TorusSmooth
