module

public import ANNS.ChapterI.SmoothSingularSimplices
public import ANNS.ChapterI.ManifoldChainComplex

/-! # Actual smooth singular chains, their boundary, and Stokes

Faces are maps on the closed standard simplex. The boundary-square identity
holds as an equality of chains, using the already proved alternating-sum
cancellation. Stokes then holds on every finite chain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold BigOperators

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

abbrev Chain (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) := Simplex E M n →₀ ℂ

def simplexBoundary (σ : Simplex E M (n+1)) : Chain E M n :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • Finsupp.single (face σ j) 1

def boundary : Chain E M (n+1) →ₗ[ℂ] Chain E M n :=
  Finsupp.linearCombination ℂ simplexBoundary

theorem boundary_single (σ : Simplex E M (n+1)) (z : ℂ) :
    boundary (Finsupp.single σ z)=z • simplexBoundary σ := by simp [boundary]

theorem boundary_simplexBoundary (σ : Simplex E M (n+2)) : boundary (simplexBoundary σ)=0 := by
  classical
  have he : boundary (simplexBoundary σ)=
      ∑ j : Fin (n+3),((-1 : ℤ)^j.val) • simplexBoundary (face σ j) := by
    rw [simplexBoundary,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul,boundary_single,one_smul]
  rw [he]
  simp only [simplexBoundary,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply SimplexCurrents.alternating_double_sum_zero n
  intro i j h
  rw [face_comp_ordered σ i j h]

theorem boundary_square (s : Chain E M (n+2)) : boundary (boundary s)=0 := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add,hs,ht,add_zero]
  | single σ z => rw [boundary_single,map_smul,boundary_simplexBoundary,smul_zero]

theorem boundary_comp (n : ℕ) :
    (boundary (E := E) (M := M) (n := n)).comp (boundary (n := n+1))=0 := by
  apply LinearMap.ext
  exact boundary_square

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def chainCurrent : Chain E M n →ₗ[ℂ] StrongDual ℂ (ManifoldSimplexCurrents.SmoothForms (m := n) A) :=
  Finsupp.linearCombination ℂ (current A)

theorem chainCurrent_single (σ : Simplex E M n) (z : ℂ) :
    chainCurrent A (Finsupp.single σ z)=z • current A σ := by simp [chainCurrent]

theorem chainCurrent_simplexBoundary (σ : Simplex E M (n+1)) :
    chainCurrent A (simplexBoundary σ)=∑ j : Fin (n+2),((-1 : ℤ)^j.val) • current A (face σ j) := by
  simp only [simplexBoundary,map_sum,map_zsmul,chainCurrent_single,one_smul]

theorem chain_stokes (s : Chain E M (n+1)) (η : ManifoldSimplexCurrents.SmoothForms (m := n) A) :
    chainCurrent A s (ManifoldExteriorDerivative.smoothDCLM A η)=chainCurrent A (boundary s) η := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add,add_apply,hs,ht]
  | single σ z =>
    rw [chainCurrent_single,boundary_single,map_smul,chainCurrent_simplexBoundary]
    simp only [smul_apply,stokes,sum_apply]

theorem current_boundary (s : Chain E M (n+1)) (q : ℕ) :
    ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A s)=
      ((-1 : ℂ)^(q+1)) • chainCurrent A (boundary s) := by
  apply ContinuousLinearMap.ext
  intro η
  rw [ManifoldExteriorDerivative.compactCurrentD_apply,chain_stokes]
  rfl

theorem current_cycle_closed (s : Chain E M (n+1)) (q : ℕ) (hs : boundary s=0) :
    ManifoldExteriorDerivative.compactCurrentD A q (chainCurrent A s)=0 := by
  rw [current_boundary,hs,map_zero]
  apply ContinuousLinearMap.ext
  intro η
  exact mul_zero _

end ANNS.SmoothSingular
