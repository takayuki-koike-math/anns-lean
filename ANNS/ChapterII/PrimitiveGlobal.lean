module

public import ANNS.ChapterII.PrimitiveCycles
public import ANNS.ChapterI.NativeIdentityGlobalPeriod

/-! # ANNS II.3.84. Global scalar de Rham cohomology and the good-cover comparison

For a covering of the entire manifold, the source is literally the global
scalar de Rham quotient used for the integration map of Chapter I.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison

open OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat

variable (E : Type*) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M) (hU : Good U)
open Bundle SmoothSingular

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hu : iSup U = ⊤)

def toGlobal (q : ℕ) : ScalarH E U q ≃ₗ[ℂ] ManifoldDeRham.Cohomology D q := by
  unfold ScalarH
  rw [show ambient U = ⊤ from hu]
  exact topScalarCohomologyEquiv (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D q

def globalComparison (q : ℕ) :
    ManifoldDeRham.Cohomology D q ≃+ Hc (GX M ℂ) U q :=
  (toGlobal E U D hu q).toAddEquiv.symm.trans (scalarComparison E U hU q)

def example_3_84_global : ManifoldDeRham.Cohomology D 1 ≃+ Hc (GX M ℂ) U 1 :=
  globalComparison E U hU D hu 1

theorem example_3_84_global_iff (a : ScalarForm E U) (z : A (GX M ℂ) U 1)
    (hz : d (GX M ℂ) U 1 z = 0) :
    example_3_84_global E U hU D hu (toGlobal E U D hu 1 (ScalarClass E U a)) = cl z hz ↔
      ∃ f : Functions E U, Represents E U a z f := by
  change scalarComparison E U hU 1 ((toGlobal E U D hu 1).symm
    (toGlobal E U D hu 1 (ScalarClass E U a))) = _ ↔ _
  rw [LinearEquiv.symm_apply_apply]
  exact example_3_84_iff E U hU a z hz

theorem example_3_84_global_period
    (a : ScalarForm E U) (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)
    (he : example_3_84_global E U hU D hu (toGlobal E U D hu 1 (ScalarClass E U a)) = cl z hz)
    (s : IntegerSmoothSingular.Chain (E := E) (M := M) 1) (hs : IntegerSmoothSingular.boundary s = 0)
    (l : M → κ) (hl : ∀ x, x ∈ U (l x)) (j : Simplex E M 1 → κ)
    (hj : ∀ σ ∈ s.support, ∀ x, σ.val x ∈ U (j σ)) :
    Finsupp.linearCombination ℤ (periodEdge E U D hu a) s =
      Finsupp.linearCombination ℤ (evaluateEdge E U z l j) s :=
  example_3_84_integer_period E U hU D hu a z hz
    ((example_3_84_iff E U hU a z hz).mpr
      ((example_3_84_global_iff E U hU D hu a z hz).mp he)) s hs l hl j hj

end ANNS.ChapterII.Primitive
