module

public import ANNS.ChapterI.DiffeomorphismChart
public import ANNS.ChapterI.IntegerCurrentComplex
public import ANNS.ChapterI.FormDegreeBounds

/-! # Native LF currents on a manifold diffeomorphic to the cube

The actual signed current complex is indexed by all integers. An actual
diffeomorphism, without an additional atlas-compatibility premise, computes
its homology: one copy of C in degree zero, and zero in every other degree.
This includes dimension zero and both ends of the complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

local instance instDiffeomorphicCubeAdd : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instDiffeomorphicCubeModule : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instDiffeomorphicCubeTopology : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instDiffeomorphicCubeSMul : ∀ p,ContinuousSMul ℂ (ManifoldCompactDeRham.Space A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance instDiffeomorphicCubeConstSMul : ∀ p,ContinuousConstSMul ℂ (ManifoldCompactDeRham.Space A K p) :=
  fun _ ↦ inferInstance

def geometricComplex (n : ℕ) := ContinuousDualComplex.integerComplex
  (testDifferential A K) (testDifferential_square A K) n

abbrev GeometricCohomology (n : ℕ) (q : ℤ) := (geometricComplex A K n).homology q

def geometricUnsignedEquiv (n p : ℕ) :
    GeometricCohomology A K n ((n : ℤ)-p) ≃ₗ[ℂ] Cohomology A K p :=
  ContinuousDualComplex.integerUnsignedEquiv _ _ n p

theorem geometric_above (n : ℕ) (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (GeometricCohomology A K n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

theorem geometric_below (q : ℤ) (hq : q<0) :
    Subsingleton (GeometricCohomology A K (Module.finrank ℝ E) q) :=
  ContinuousDualComplex.integerHomology_below _ _ _
    (FormDegreeBounds.bundleTests_subsingleton A K) q hq

end ANNS.ManifoldCurrents

namespace ANNS.CompactCube

theorem standardDomain_nonempty (n : ℕ) : Nonempty (standardDomain n) :=
  ⟨⟨fun _ ↦ 1/2,fun _ ↦ by constructor <;> norm_num⟩⟩

end ANNS.CompactCube

namespace ANNS.ManifoldCurrents

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)

attribute [local instance] instDiffeomorphicCubeAdd instDiffeomorphicCubeModule
  instDiffeomorphicCubeTopology instDiffeomorphicCubeSMul instDiffeomorphicCubeConstSMul

def diffeomorphicCubeTopEquiv : Cohomology A K n ≃ₗ[ℂ] ℂ :=
  cubeChartTopEquiv A (DiffeomorphismChart.chart _ (CompactCube.standardDomain_nonempty n) f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f)
    (DiffeomorphismChart.chart_source _ _ f) (DiffeomorphismChart.targetOpen_eq _ _ f) K

include f in
theorem diffeomorphicCube_off_top (p : ℕ) (hp : p ≠ n) : Subsingleton (Cohomology A K p) :=
  cubeChart_off_top A (DiffeomorphismChart.chart _ (CompactCube.standardDomain_nonempty n) f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f)
    (DiffeomorphismChart.chart_source _ _ f) (DiffeomorphismChart.targetOpen_eq _ _ f) K p hp

def diffeomorphicCubeZeroEquiv : GeometricCohomology A K n 0 ≃ₗ[ℂ] ℂ :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)).trans
    (diffeomorphicCubeTopEquiv A K f)

include f in
theorem diffeomorphicCube_off_zero (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (GeometricCohomology A K n q) := by
  by_cases hb : (n : ℤ)<q
  · exact geometric_above A K n q hb
  · let p := ((n : ℤ)-q).toNat
    have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
    have hp : p ≠ n := by omega
    let := diffeomorphicCube_off_top A K f p hp
    let e : GeometricCohomology A K n q ≃ₗ[ℂ] Cohomology A K p :=
      ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q he
    exact ⟨fun a b ↦ e.injective (Subsingleton.elim _ _)⟩

end ANNS.ManifoldCurrents
