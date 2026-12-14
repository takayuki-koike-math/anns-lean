module

public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Actual differential forms on a zero-dimensional vector space

These are the base cases for the compact cube calculation in I.8.47 and
the zero-dimensional scalar Laplacian in I.8.59.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function TopologicalSpace ContinuousAlternatingMap
open scoped ContDiff Distributions

namespace ANNS.ZeroDimensionalForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem positive_form_zero {p : ℕ} (a : E [⋀^Fin (p+1)]→L[ℝ] F) : a=0 := by
  ext v
  exact a.map_coord_zero (0 : Fin (p+1)) (Subsingleton.elim _ _)

theorem exterior_derivative_zero {p : ℕ} (η : E → E [⋀^Fin p]→L[ℝ] F) (x : E) :
    extDeriv η x=0 := positive_form_zero _

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open CompactDeRham ExteriorDerivative

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem positive_test_zero (U : Opens E) {p : ℕ} (η : Space (F := F) U (p+1)) : η=0 := by
  apply TestFunction.ext
  exact fun x ↦ positive_form_zero (η x)

theorem differential_zero (U : Opens E) (p : ℕ) (η : Space (F := F) U p) : d U p η=0 :=
  positive_test_zero U _

def constantTest (c : F) : Space (F := F) (⊤ : Opens E) 0 :=
  ⟨fun _ ↦ constOfIsEmpty ℝ E (Fin 0) c,contDiff_const,
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _),subset_univ _⟩

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem constantTest_apply (c : F) (x : E) (v : Fin 0 → E) : constantTest c x v=c := rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem zero_test_ext {η ζ : Space (F := F) (⊤ : Opens E) 0}
    (h : η 0 Fin.elim0=ζ 0 Fin.elim0) : η=ζ := by
  apply TestFunction.ext
  intro x
  ext v
  have hx : x=0 := Subsingleton.elim _ _
  have hv : v=Fin.elim0 := funext (fun i ↦ Fin.elim0 i)
  simpa only [hx,hv] using h

end ANNS.ZeroDimensionalForms
