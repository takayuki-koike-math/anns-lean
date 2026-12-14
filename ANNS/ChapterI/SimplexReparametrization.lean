module

public import ANNS.ChapterI.SmoothSimplexCurrents
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! # Actual reparametrization and orientation of near-simplex currents

A smooth open partial homeomorphism need only be defined near the simplex.
It preserves the simplex as a set. The chain rule and the Jacobian theorem
prove that the current is unchanged for positive determinant, and negated for
negative determinant. These are genuine changes of parameter, not frame swaps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothSimplexCurrents
open ExteriorPairing

/-- Ordinary smooth reparametrization near the parameter simplex. -/
structure Reparametrization (m : ℕ) where
  change : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ)
  smooth : ContDiffOn ℝ ∞ change change.source
  contains : SimplexCurrents.simplex m ⊆ change.source
  image_eq : change '' SimplexCurrents.simplex m=SimplexCurrents.simplex m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (σ : NearSimplex E m) (R : Reparametrization m)

def reparametrize : NearSimplex E m where
  map := σ.map ∘ R.change
  neighborhood := R.change.source ∩ R.change ⁻¹' σ.neighborhood
  isOpen := R.change.isOpen_inter_preimage σ.isOpen
  contains := fun _ hx ↦ ⟨R.contains hx,σ.contains (R.image_eq ▸ mem_image_of_mem R.change hx)⟩
  smooth := σ.smooth.comp (R.smooth.mono inter_subset_left) (fun _ hx ↦ hx.2)

theorem reparametrize_map (x : Fin m → ℝ) : (reparametrize σ R).map x=σ.map (R.change x) := rfl

theorem reparametrize_image :
    (reparametrize σ R).map '' SimplexCurrents.simplex m=σ.map '' SimplexCurrents.simplex m := by
  change (σ.map ∘ R.change) '' SimplexCurrents.simplex m=_
  rw [image_comp,R.image_eq]

theorem reparametrize_coefficient (η : SmoothFields.Space E (Form E ℂ (Fin m)))
    {x : Fin m → ℝ} (hx : x ∈ SimplexCurrents.simplex m) :
    ParametrizedForms.pullbackValue (reparametrize σ R).map (Pi.basisFun ℝ (Fin m)) η.val x=
      (fderiv ℝ R.change x).det •
        ParametrizedForms.pullbackValue σ.map (Pi.basisFun ℝ (Fin m)) η.val (R.change x) := by
  have hR : DifferentiableAt ℝ R.change x :=
    (R.smooth.differentiableOn (by simp)).differentiableAt (R.change.open_source.mem_nhds (R.contains hx))
  have hσ : DifferentiableAt ℝ σ.map (R.change x) :=
    (σ.smooth.differentiableOn (by simp)).differentiableAt
      (σ.isOpen.mem_nhds (σ.contains (R.image_eq ▸ mem_image_of_mem R.change hx)))
  unfold ParametrizedForms.pullbackValue ParametrizedForms.derivativeFrame
  change (η.val (σ.map (R.change x))) (fun i ↦ fderiv ℝ (σ.map ∘ R.change) x (Pi.basisFun ℝ (Fin m) i))=_
  rw [fderiv_comp x hσ hR]
  exact OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin m))
    (((η.val (σ.map (R.change x))).compContinuousLinearMap (fderiv ℝ σ.map (R.change x))).toAlternatingMap)
    (fderiv ℝ R.change x).toLinearMap

theorem current_eq_pullbackIntegral (τ : NearSimplex E m)
    (η : SmoothFields.Space E (Form E ℂ (Fin m))) :
    current τ η=∫ x in SimplexCurrents.simplex m,
      ParametrizedForms.pullbackValue τ.map (Pi.basisFun ℝ (Fin m)) η.val x := rfl

theorem current_reparametrize_positive
    (hpos : ∀ x ∈ SimplexCurrents.simplex m,0 < (fderiv ℝ R.change x).det) :
    current (reparametrize σ R)=current σ := by
  ext η
  rw [current_eq_pullbackIntegral,current_eq_pullbackIntegral]
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume
    (SimplexCurrents.simplex_isCompact m).measurableSet
    (fun x hx ↦ ((R.smooth.differentiableOn (by simp)).differentiableAt
      (R.change.open_source.mem_nhds (R.contains hx))).hasFDerivAt.hasFDerivWithinAt)
    (R.change.injOn.mono R.contains)
    (ParametrizedForms.pullbackValue σ.map (Pi.basisFun ℝ (Fin m)) η.val)
  rw [R.image_eq] at H
  rw [H]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact m).measurableSet
  intro x hx
  dsimp only
  rw [reparametrize_coefficient σ R η hx,abs_of_pos (hpos x hx)]

theorem current_reparametrize_negative
    (hneg : ∀ x ∈ SimplexCurrents.simplex m,(fderiv ℝ R.change x).det < 0) :
    current (reparametrize σ R)=-current σ := by
  ext η
  change current (reparametrize σ R) η=-(current σ η)
  rw [current_eq_pullbackIntegral,current_eq_pullbackIntegral]
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume
    (SimplexCurrents.simplex_isCompact m).measurableSet
    (fun x hx ↦ ((R.smooth.differentiableOn (by simp)).differentiableAt
      (R.change.open_source.mem_nhds (R.contains hx))).hasFDerivAt.hasFDerivWithinAt)
    (R.change.injOn.mono R.contains)
    (ParametrizedForms.pullbackValue σ.map (Pi.basisFun ℝ (Fin m)) η.val)
  rw [R.image_eq] at H
  rw [H,← integral_neg]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact m).measurableSet
  intro x hx
  dsimp only
  rw [reparametrize_coefficient σ R η hx,abs_of_neg (hneg x hx),neg_smul,neg_neg]

end ANNS.SmoothSimplexCurrents
