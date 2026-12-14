module

public import ANNS.Foundations
public import ANNS.ChapterI.ExteriorPairing

/-! # Finite complex coordinate models for actual real alternating forms

Evaluation on words in a real basis separates actual alternating forms with
complex coefficients. It proves complex finite dimensionality and constructs
a continuous complex linear equivalence to a finite complex coordinate space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {κ ν : Type*} [Fintype κ] (b : Module.Basis ν ℝ E)

def formCoefficients : Form E F κ →ₗ[ℂ] ((κ → ν) → F) where
  toFun α w := α (fun i ↦ b (w i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem formCoefficients_injective : Injective (formCoefficients (F := F) (κ := κ) b) := by
  intro α β h
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ ↦ b)
  exact fun w ↦ congrFun h w

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

theorem finiteDimensional_form : FiniteDimensional ℂ (Form E F κ) :=
  FiniteDimensional.of_injective (formCoefficients (κ := κ) (Module.finBasis ℝ E))
    (formCoefficients_injective (F := F) (κ := κ) (Module.finBasis ℝ E))

/-- An actual complex continuous coordinate equivalence, including zero-dimensional cases. -/
def formModelEquiv : Form E F κ ≃L[ℂ] (Fin (Module.finrank ℂ (Form E F κ)) → ℂ) := by
  letI := finiteDimensional_form (E := E) (F := F) (κ := κ)
  exact (Module.finBasis ℂ (Form E F κ)).equivFunL

theorem formModelEquiv_symm_apply (α : Form E F κ) :
    (formModelEquiv (E := E) (F := F) (κ := κ)).symm (formModelEquiv α)=α :=
  (formModelEquiv (E := E) (F := F) (κ := κ)).symm_apply_apply α

theorem formModelEquiv_apply_symm (v : Fin (Module.finrank ℂ (Form E F κ)) → ℂ) :
    formModelEquiv ((formModelEquiv (E := E) (F := F) (κ := κ)).symm v)=v :=
  (formModelEquiv (E := E) (F := F) (κ := κ)).apply_symm_apply v

end ANNS.ExteriorPairing
