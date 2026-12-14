module

public import ANNS.ChapterI.EuclideanHodgeFormalAdjoint
public import ANNS.ChapterI.ZeroDimensionalForms

/-! # Mini-Exercise I.8.59 in every Euclidean dimension

In positive dimension the operator below is the actual Hodge star formula
for d-dagger composed with exterior differentiation. The imported theorems
prove its Hermitian wedge and integral formal-adjoint characterizations.
In dimension zero every positive-degree alternating form vanishes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ContDiff

namespace ANNS.EuclideanHodge

def scalarHodgeLaplacian : (N : ℕ) → ((Fin N → ℝ) → ℂ) → (Fin N → ℝ) → ℂ
  | 0,_,_ => 0
  | n+1,f,x => codifferentialOne n (extDeriv (functionForm n f)) x Fin.elim0

theorem zero_dimensional_differential (f : (Fin 0 → ℝ) → ℂ) (x : Fin 0 → ℝ) :
    extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0 → ℝ) (Fin 0) (f y)) x=0 :=
  ZeroDimensionalForms.exterior_derivative_zero _ _

theorem miniExercise_I_8_59 (N : ℕ) (f : (Fin N → ℝ) → ℂ) {x : Fin N → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    scalarHodgeLaplacian N f x=
      -∑ i : Fin N,fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1) := by
  cases N with
  | zero => simp [scalarHodgeLaplacian]
  | succ n => exact hodge_laplacian_function n f hf Fin.elim0

end ANNS.EuclideanHodge
