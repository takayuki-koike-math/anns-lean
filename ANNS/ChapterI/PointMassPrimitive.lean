module

public import ANNS.ChapterI.ManifoldDiracCurrents

/-! # An explicit primitive for a finite family of point masses

The formula is the finite weighted sum of integration currents on smooth
curves from a common basepoint. Its derivative is the requested point-mass
sum minus the total charge concentrated at that basepoint.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold BigOperators

namespace ANNS.ManifoldDirac
open ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {J : Type*} [Fintype J] (base : M) (x : J → M)
    (γ : J → ℝ → M) (hγ : ∀ j,ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (γ j))
    (h0 : ∀ j,γ j 0=base) (h1 : ∀ j,γ j 1=x j) (a : J → ℂ)

local instance pointPrimitiveModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance pointPrimitiveModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance pointPrimitiveModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance pointPrimitiveFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def weightedCurveCurrent : StrongDual ℂ (ManifoldDeRham.Space A 1) :=
  ∑ j,a j • curveCurrent A (γ j) (hγ j)

include h0 h1 in
theorem weightedCurveCurrent_boundary :
    compactCurrentD (p := 0) A 1 (weightedCurveCurrent A γ hγ a)=
      pointMassSum A x a-(∑ j,a j) • dirac A base := by
  rw [weightedCurveCurrent,map_sum]
  simp_rw [map_smul,curveCurrent_boundary,h0,h1]
  apply ContinuousLinearMap.ext
  intro α
  simp only [pointMassSum,sum_apply,smul_apply,sub_apply,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,Finset.sum_mul]

include h0 h1 in
theorem weightedCurveCurrent_solution (ha : (∑ j,a j)=0) :
    compactCurrentD (p := 0) A 1 (weightedCurveCurrent A γ hγ a)=pointMassSum A x a := by
  rw [weightedCurveCurrent_boundary A base x γ hγ h0 h1 a,ha]
  apply ContinuousLinearMap.ext
  intro α
  change pointMassSum A x a α-(0 : ℂ)*dirac A base α=pointMassSum A x a α
  ring

end ANNS.ManifoldDirac
