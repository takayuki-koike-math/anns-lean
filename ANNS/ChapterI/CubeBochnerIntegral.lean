module

public import ANNS.ChapterI.CubeMeasureCoordinates

/-! # The iterated cube functional is the ordinary Bochner integral

Continuous alternating evaluation commutes with interval integration. Test
support removes the interval cutoff, and Fubini identifies the recursive
functional with integration of the actual top-form coefficient against
product Lebesgue measure. The proof includes dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactCylinder ExteriorDerivative FormHomotopy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem coefficient_integrate (n : ℕ) (η : Tests (Model (n+1)) F (n+1) (domain (n+1)))
    (x : Model n) : coefficient n (integrate (domain n) η) x=
      ∫ t in (0 : ℝ)..1,coefficient (n+1) η (t,x) := by
  let ev : (Model n [⋀^Fin n]→L[ℝ] F) →L[ℝ] F :=
    { toFun := fun a ↦ a (frame n)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_eval_const (frame n) }
  have hi : IntervalIntegrable (fun t : ℝ ↦ timeContraction (η (t,x))) volume 0 1 :=
    ((timeContraction (E := Model n) (F := F) (p := n)).continuous.comp (η.contDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
  exact (ev.intervalIntegral_comp_comm hi).symm

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem interval_coefficient_eq_integral (n : ℕ)
    (η : Tests (Model (n+1)) F (n+1) (domain (n+1))) (x : Model n) :
    (∫ t in (0 : ℝ)..1,coefficient (n+1) η (t,x))=
      ∫ t : ℝ,coefficient (n+1) η (t,x) := by
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have htx : (t,x) ∉ domain (n+1) := fun h ↦ ht ⟨h.1.1,le_of_lt h.1.2⟩
  change η (t,x) (frame (n+1))=0
  rw [η.zero_on_compl htx]
  rfl

theorem zero_volume_univ : (volume : Measure (Model 0)) univ=1 := by
  change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) univ=1
  simp

theorem integralCLM_eq_integral : ∀ (n : ℕ) (η : Tests (Model n) F n (domain n)),
    Coefficients.integralCLM F n η=∫ x : Model n,coefficient n η x
  | 0,η => by
    have he : coefficient 0 η=fun _ : Model 0 ↦ η 0 Fin.elim0 := by
      funext x
      change η x Fin.elim0=η 0 Fin.elim0
      rw [Subsingleton.elim x 0]
    rw [he,integral_const]
    change η 0 Fin.elim0=((volume : Measure (Model 0)) univ).toReal • η 0 Fin.elim0
    rw [zero_volume_univ,ENNReal.toReal_one,one_smul]
  | n+1,η => by
    change Coefficients.integralCLM F n (integrate (domain n) η)=_
    rw [integralCLM_eq_integral n]
    have hp : Integrable (coefficient (n+1) η)
        ((volume : Measure ℝ).prod (volume : Measure (Model n))) := coefficient_integrable (n+1) η
    calc
      _ = ∫ x : Model n,∫ t : ℝ,coefficient (n+1) η (t,x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x ↦
          (coefficient_integrate n η x).trans (interval_coefficient_eq_integral n η x))
      _ = _ := (integral_prod_symm _ hp).symm

theorem integralCLM_eq_setIntegral (n : ℕ) (η : Tests (Model n) F n (domain n)) :
    Coefficients.integralCLM F n η=∫ x in (domain n : Set (Model n)),coefficient n η x := by
  rw [integralCLM_eq_integral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  change η x (frame n)=0
  rw [η.zero_on_compl hx]
  rfl

theorem constantCurrent_integral (n : ℕ) (ℓ : StrongDual ℂ F)
    (η : Tests (Model n) F n (domain n)) :
    Coefficients.constantCurrent F n ℓ η=ℓ (∫ x in (domain n : Set (Model n)),coefficient n η x) := by
  change ℓ (Coefficients.integralCLM F n η)=_
  rw [integralCLM_eq_setIntegral]

end ANNS.CompactCube
