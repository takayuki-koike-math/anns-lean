module

public import ANNS.ChapterI.ChartReconstructionContinuity
public import ANNS.ChapterI.ManifoldCurrentComplex
public import ANNS.ChapterI.CurrentDiffeomorphism

/-! # Full-chart identification of actual LF-current cohomology

The continuous cochain identification is transposed and descended to the
actual kernel/range quotients. No closed-range or distribution-extension
assumption is used. The standard cube calculation therefore applies to
native manifold LF currents, in every nonnegative test degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold Distributions

namespace ANNS.ManifoldCurrents
open ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : c.source=univ) (K : CompactExhaustion M)

local instance instChartCurrentCohomologyAdd : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instChartCurrentCohomologyModule : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instChartCurrentCohomologyTopology : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance

def chartCohomologyEquiv (p : ℕ) : Cohomology A K p ≃ₗ[ℂ]
    EuclideanCurrents.Cohomology (F := ℂ) (targetOpen c) p :=
  (ContinuousDualComplex.cohomologyEquiv (testDifferential A K)
    (fun p ↦ ExteriorDerivative.testD E ℂ p (targetOpen c))
    (testDifferential_square A K) (fun p ↦ ExteriorDerivative.testD_comp_testD E ℂ p (targetOpen c))
    (fun p ↦ (ChartCompactForms.continuousEquiv (p := p) A c hc hs K).toContinuousLinearMap)
    (fun _ η ↦ (ChartCompactForms.equiv_d A c hc hs K η).symm)
    (fun p ↦ (ChartCompactForms.continuousEquiv (p := p) A c hc hs K).symm.toContinuousLinearMap)
    (fun _ η ↦ (ChartCompactForms.equiv_symm_d A c hc hs K η).symm)
    (fun _ η ↦ (ChartCompactForms.continuousEquiv A c hc hs K).apply_symm_apply η)
    (fun _ η ↦ (ChartCompactForms.continuousEquiv A c hc hs K).symm_apply_apply η) p).symm

def chartCurrent (p : ℕ) : Current A K p →L[ℂ]
    EuclideanCurrents.Current (F := ℂ) (targetOpen c) p :=
  Distribution.extend (ChartCompactForms.continuousEquiv A c hc hs K).symm.toContinuousLinearMap

omit [T2Space M] in
theorem chartCurrent_apply (p : ℕ) (T : Current A K p)
    (η : CompactDeRham.Space (F := ℂ) (targetOpen c) p) :
    chartCurrent A c hc hs K p T η=T ((ChartCompactForms.equiv A c hc hs K).symm η) := rfl

theorem chartCurrent_d (p : ℕ) (T : Current A K (p+1)) :
    EuclideanCurrents.differential (targetOpen c) p (chartCurrent A c hc hs K (p+1) T)=
      chartCurrent A c hc hs K p (differential A K p T) := by
  apply ContinuousLinearMap.ext
  intro η
  change T ((ChartCompactForms.equiv A c hc hs K).symm (CompactDeRham.d (targetOpen c) p η))=
    T (ManifoldCompactDeRham.d A K p ((ChartCompactForms.equiv A c hc hs K).symm η))
  rw [ChartCompactForms.equiv_symm_d]

end ANNS.ManifoldCurrents

namespace ANNS.ManifoldCurrents

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hs : c.source=univ) (ht : ChartScalarReconstruction.targetOpen c=CompactCube.standardDomain n)
    (K : CompactExhaustion M)

def cubeChartCohomologyEquiv (p : ℕ) : Cohomology A K p ≃ₗ[ℂ]
    EuclideanCurrents.Cohomology (F := ℂ) (CompactCube.standardDomain n) p := by
  have e := chartCohomologyEquiv A c hc hs K p
  rw [ht] at e
  exact e

include hc hs ht in
theorem cubeChart_off_top (p : ℕ) (hp : p ≠ n) : Subsingleton (Cohomology A K p) := by
  let : Subsingleton (EuclideanCurrents.Cohomology (F := ℂ) (CompactCube.standardDomain n) p) :=
    EuclideanCurrents.standardCube_off_top n p hp
  exact ⟨fun a b ↦ (cubeChartCohomologyEquiv A c hc hs ht K p).injective (Subsingleton.elim _ _)⟩

def cubeChartTopEquiv : Cohomology A K n ≃ₗ[ℂ] ℂ :=
  (cubeChartCohomologyEquiv A c hc hs ht K n).trans (EuclideanCurrents.standardCubeTopEquiv n)

end ANNS.ManifoldCurrents
