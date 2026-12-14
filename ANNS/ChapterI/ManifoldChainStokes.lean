module

public import ANNS.ChapterI.ManifoldSimplexStokes

/-! # I.8.22: actual oriented face chains and their Stokes currents

The boundary chain is a finite sum of the actual opposite-vertex face maps.
Stokes for finite chains follows from the proved manifold-simplex theorem.
The resulting boundary currents are closed, by the proved square-zero identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {n : ℕ}

def simplexBoundary (σ : NearSimplex E M (n+1)) : NearSimplex E M n →₀ ℂ :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • Finsupp.single (faceSimplex σ j) 1

def chainBoundary : (NearSimplex E M (n+1) →₀ ℂ) →ₗ[ℂ] (NearSimplex E M n →₀ ℂ) :=
  Finsupp.linearCombination ℂ simplexBoundary

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chainBoundary_single (σ : NearSimplex E M (n+1)) (z : ℂ) :
    chainBoundary (Finsupp.single σ z)=z • simplexBoundary σ := by
  simp [chainBoundary]

variable (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldChainStokesModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldChainStokesModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldChainStokesModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin n)) := inferInstance
local instance instManifoldChainStokesFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin n) x) :=
  fun _ ↦ inferInstance

theorem chainCurrent_simplexBoundary (σ : NearSimplex E M (n+1)) :
    chainCurrent A (simplexBoundary σ)=boundaryCurrent A σ := by
  simp only [simplexBoundary,map_sum,map_zsmul,chainCurrent_single,one_smul,boundaryCurrent]

theorem chain_stokes (s : NearSimplex E M (n+1) →₀ ℂ) (η : SmoothForms (m := n) A) :
    chainCurrent A s (ManifoldExteriorDerivative.smoothDCLM A η)=
      chainCurrent A (chainBoundary s) η := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,add_apply,hf,hg]
  | single σ z =>
    rw [chainCurrent_single,chainBoundary_single,map_smul,chainCurrent_simplexBoundary]
    simp only [smul_apply,stokes]

theorem chain_current_stokes (s : NearSimplex E M (n+1) →₀ ℂ) (q : ℕ) :
    ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A s)=
      ((-1 : ℂ)^(q+1)) • chainCurrent A (chainBoundary s) := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,chain_stokes]
  rfl

theorem cycleCurrent_closed (s : NearSimplex E M (n+1) →₀ ℂ) (q : ℕ)
    (hs : chainBoundary s=0) :
    ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A s)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,chain_stokes,hs,map_zero]
  simp

theorem boundaryCurrent_closed (σ : NearSimplex E M (n+2)) (q : ℕ) :
    ManifoldExteriorDerivative.compactCurrentD A q (boundaryCurrent A σ)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,← stokes]
  change (-1 : ℂ)^(q+1)*current A σ
    (ManifoldExteriorDerivative.smoothD A (ManifoldExteriorDerivative.smoothD A η))=0
  rw [ManifoldExteriorDerivative.smoothD_square,map_zero,mul_zero]

theorem chainBoundaryCurrent_closed (s : NearSimplex E M (n+2) →₀ ℂ) (q : ℕ) :
    ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A (chainBoundary s))=0 := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,← chain_stokes]
  change (-1 : ℂ)^(q+1)*chainCurrent A s
    (ManifoldExteriorDerivative.smoothD A (ManifoldExteriorDerivative.smoothD A η))=0
  rw [ManifoldExteriorDerivative.smoothD_square,map_zero,mul_zero]

end ANNS.ManifoldSimplexCurrents
