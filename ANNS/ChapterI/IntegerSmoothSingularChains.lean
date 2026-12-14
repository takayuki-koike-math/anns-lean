module

public import ANNS.ChapterI.SmoothSingularCurrentPeriods
public import ANNS.ChapterI.IntegerManifoldChains

/-! # Integer smooth singular chains and the I.8.51 pairing

These simplices are actual maps on the closed simplex. The injective
complexification uses the existing coefficient map and commutes with
the face boundary. Thus integer cycles give exactly their integration
functional under the signed integer-degree current duality.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold BigOperators

namespace ANNS.IntegerSmoothSingular
open IntegerManifoldChains (complexify complexify_single complexify_injective)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

abbrev Chain (n : ℕ) := SmoothSingular.Simplex E M n →₀ ℤ

def simplexBoundary (σ : SmoothSingular.Simplex E M (n+1)) : Chain (E := E) (M := M) n :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • Finsupp.single (SmoothSingular.face σ j) 1

def boundary : Chain (E := E) (M := M) (n+1) →ₗ[ℤ] Chain (E := E) (M := M) n :=
  Finsupp.linearCombination ℤ simplexBoundary

theorem boundary_single (σ : SmoothSingular.Simplex E M (n+1)) (z : ℤ) :
    boundary (Finsupp.single σ z)=z • simplexBoundary σ := by simp [boundary]

theorem complexify_simplexBoundary (σ : SmoothSingular.Simplex E M (n+1)) :
    complexify (simplexBoundary σ)=SmoothSingular.simplexBoundary σ := by
  simp only [simplexBoundary,SmoothSingular.simplexBoundary,map_sum,map_smul,
    complexify_single,Int.cast_one]

theorem complexify_boundary (s : Chain (E := E) (M := M) (n+1)) :
    complexify (boundary s)=SmoothSingular.boundary (complexify s) := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add,hs,ht]
  | single σ z =>
    rw [boundary_single,map_smul,complexify_simplexBoundary,complexify_single,SmoothSingular.boundary_single]
    simp only [Int.cast_smul_eq_zsmul]

theorem boundary_square (s : Chain (E := E) (M := M) (n+2)) : boundary (boundary s)=0 := by
  apply complexify_injective
  rw [complexify_boundary,complexify_boundary,SmoothSingular.boundary_square,map_zero]

theorem cycle_iff_complexify (s : Chain (E := E) (M := M) (n+1)) :
    boundary s=0 ↔ SmoothSingular.boundary (complexify s)=0 := by
  rw [← complexify_boundary,← (complexify (α := SmoothSingular.Simplex E M n)).map_zero]
  exact complexify_injective.eq_iff.symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instIntegerSmoothPeriodsKerAdd (p : ℕ) :
    AddCommGroup (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.addCommGroup
local instance instIntegerSmoothPeriodsKerModule (p : ℕ) :
    Module ℂ (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker :=
  (ManifoldExteriorDerivative.smoothDCLM (p := p) A).ker.module

def integrationClass (N p : ℕ) (s : Chain (E := E) (M := M) (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.IntegerCohomology A N ((N : ℤ)-(p+1 : ℕ)) :=
  SmoothSingular.integerIntegrationClass A N p (complexify s) ((cycle_iff_complexify s).mp hs)

theorem duality_integrationClass (N p : ℕ)
    [T2Space (ManifoldDeRham.PositiveCohomology A (p+1))]
    (s : Chain (E := E) (M := M) (p+1)) (hs : boundary s=0) :
    ManifoldCompactCurrent.integerPositiveDuality A N p (integrationClass A N p s hs)=
      SmoothSingular.period A p (complexify s) ((cycle_iff_complexify s).mp hs) :=
  SmoothSingular.integerDuality_integrationClass A N p _ _

def zeroIntegrationClass (N : ℕ) (s : Chain (E := E) (M := M) 0) :
    ManifoldCompactCurrent.IntegerCohomology A N N :=
  SmoothSingular.integerZeroIntegrationClass A N (complexify s)

theorem zeroDuality_integrationClass (N : ℕ) [T2Space (ManifoldDeRham.PositiveCohomology A 0)]
    (s : Chain (E := E) (M := M) 0) :
    ManifoldCompactCurrent.integerZeroDuality A N (zeroIntegrationClass A N s)=
      SmoothSingular.zeroPeriod A (complexify s) :=
  SmoothSingular.integerZeroDuality_integrationClass A N _

end ANNS.IntegerSmoothSingular
