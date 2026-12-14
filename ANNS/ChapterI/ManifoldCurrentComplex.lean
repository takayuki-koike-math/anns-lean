module

public import ANNS.ChapterI.ManifoldCompactDeRham
public import ANNS.ChapterI.ContinuousDualComplexMaps

/-! # Cohomology of actual native LF currents in every test degree

Currents are continuous linear functionals on the native compactly
supported smooth forms, with their established LF topology. This is the
transpose complex, including the endpoint at test degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldCurrents
open ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

local instance instManifoldCurrentComplexAdd : ∀ p,AddCommGroup (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instManifoldCurrentComplexModule : ∀ p,Module ℂ (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance
local instance instManifoldCurrentComplexTopology : ∀ p,TopologicalSpace (ManifoldCompactDeRham.Space A K p) := fun _ ↦ inferInstance

abbrev Current (p : ℕ) := StrongDual ℂ (ManifoldCompactDeRham.Space A K p)

def testDifferential (p : ℕ) : ManifoldCompactDeRham.Space A K p →L[ℂ]
    ManifoldCompactDeRham.Space A K (p+1) := testDCLM A K

theorem testDifferential_square (p : ℕ) :
    (testDifferential A K (p+1)).comp (testDifferential A K p)=0 := by
  apply ContinuousLinearMap.ext
  intro η
  exact testD_square A K η

abbrev differential (p : ℕ) := ContinuousDualComplex.differential (testDifferential A K) p

abbrev cycles (p : ℕ) := ContinuousDualComplex.cycles (testDifferential A K) p

abbrev boundary (p : ℕ) := ContinuousDualComplex.boundary (testDifferential A K)
  (testDifferential_square A K) p

abbrev Cohomology (p : ℕ) := ContinuousDualComplex.Cohomology (testDifferential A K)
  (testDifferential_square A K) p

def classOf (p : ℕ) : cycles A K p →ₗ[ℂ] Cohomology A K p :=
  ContinuousDualComplex.classOf _ _ p

theorem differential_apply (p : ℕ) (T : Current A K (p+1))
    (η : ManifoldCompactDeRham.Space A K p) :
    differential A K p T η=T (testDCLM A K η) := rfl

theorem differential_square (p : ℕ) (T : Current A K (p+2)) :
    differential A K p (differential A K (p+1) T)=0 :=
  ContinuousDualComplex.differential_square _ (testDifferential_square A K) p T

theorem classOf_zero_iff (p : ℕ) (T : cycles A K p) :
    classOf A K p T=0 ↔ ∃ S : Current A K (p+1),differential A K p S=T.val :=
  ContinuousDualComplex.classOf_zero_iff _ _ p T

end ANNS.ManifoldCurrents
