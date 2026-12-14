module

public import ANNS.ChapterI.FlatCocycleParallelFrames

/-! # ANNS I.8.50 for a flat Cousin bundle, in every nonnegative test degree

The smooth bundle, its adapted parallel connection and its square-zero are
constructed from the locally constant linear cocycle. The current group is
homology of the actual signed integer complex. Hausdorffness of the next
de Rham group is the source theorem's hypothesis, not an additional input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection FlatBundleCurrents

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

@[reducible] def nativeDeRham : ℕ → Type _
  | 0 => ZeroCohomology A (c.nativeConnection hc A)
  | p+1 => PositiveCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) p

instance nativeDeRhamAdd (q : ℕ) : AddCommGroup (c.nativeDeRham hc A q) := by
  cases q <;> exact inferInstance

instance nativeDeRhamModule (q : ℕ) : Module ℂ (c.nativeDeRham hc A q) := by
  cases q <;> exact inferInstance

instance nativeDeRhamTopology (q : ℕ) : TopologicalSpace (c.nativeDeRham hc A q) := by
  cases q <;> exact inferInstance

abbrev nativeCompactCohomology (q : ℤ) :=
  CompactGeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
    (Module.finrank ℝ E) q

def nativeCompactDegreeEquiv (q q' : ℤ) (h : q=q') :
    c.nativeCompactCohomology hc A q ≃ₗ[ℂ] c.nativeCompactCohomology hc A q' :=
  (CategoryTheory.eqToIso (congrArg (c.nativeCompactCohomology hc A) h)).toLinearEquiv

def nativeCompactDuality (q : ℕ) [T2Space (c.nativeDeRham hc A (q+1))] :
    c.nativeCompactCohomology hc A ((Module.finrank ℝ E : ℕ)-(q : ℤ)) ≃ₗ[ℂ]
      StrongDual ℂ (c.nativeDeRham hc A q) := by
  cases q with
  | zero =>
    exact (c.nativeCompactDegreeEquiv hc A _ _ (sub_zero _)).trans
      (compactZeroDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) (Module.finrank ℝ E))
  | succ p =>
    exact compactPositiveDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) p

def nativeCompactFiniteDuality (q : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    c.nativeCompactCohomology hc A ((Module.finrank ℝ E : ℕ)-(q : ℤ)) ≃ₗ[ℂ]
      Module.Dual ℂ (c.nativeDeRham hc A q) := by
  cases q with
  | zero =>
    exact (c.nativeCompactDegreeEquiv hc A _ _ (sub_zero _)).trans
      (compactFiniteZeroDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) (Module.finrank ℝ E))
  | succ p =>
    exact compactFinitePositiveDuality A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
      (Module.finrank ℝ E) p

theorem nativeCompact_finrank (q : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    Module.finrank ℂ (c.nativeCompactCohomology hc A ((Module.finrank ℝ E : ℕ)-(q : ℤ)))=
      Module.finrank ℂ (c.nativeDeRham hc A q) := by
  rw [(c.nativeCompactFiniteDuality hc A q).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.CousinData.Cocycle
