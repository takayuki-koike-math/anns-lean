module

public import ANNS.ChapterI.NativeCompactFiniteDimension
public import ANNS.ChapterI.NativeFiniteDiffeomorphicCover
public import ANNS.ChapterI.StandardCubeCohomology

/-! # Actual compact-support flat cohomology on smooth cube domains and their finite covers

The actual local diffeomorphism transports compactly supported forms and their
connection. Top degree is the coefficient dual, and all other degrees vanish.
The actual compact-support Mayer-Vietoris sequence gives finite dimensionality
on finite covers; the ambient manifold need not be compact or the bundle trivial.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCompact
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)
    (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : LocalDiffeomorphism.source e = Primal.Open.domain A U j)
    (ht : LocalDiffeomorphism.target e = CompactCube.standardDomain n)

def diffeomorphicCubeEquiv (p : ℕ) :
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U p ≃ₗ[ℂ]
      CompactDeRham.Cohomology (F := (Fin r → ℂ) →L[ℂ] ℂ) (CompactCube.standardDomain n) p := by
  have t := (LocalDiffeomorphism.compactCohomologyEquiv
    (F := (Fin r → ℂ) →L[ℂ] ℂ) e he hi p).symm
  rw [hs, ht] at t
  exact (OpenChart.compactCohomologyEquiv A U j hU (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) p).trans t

def diffeomorphicCubeTopEquiv :
    Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U n ≃ₗ[ℂ]
      ((Fin r → ℂ) →L[ℂ] ℂ) :=
  (diffeomorphicCubeEquiv c hc A U j hU e he hi hs ht n).trans
    (CompactCube.standardTopEquiv ((Fin r → ℂ) →L[ℂ] ℂ) n)

include hU he hi hs ht in
theorem diffeomorphicCube_off_top (p : ℕ) (hp : p ≠ n) :
    Subsingleton (Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U p) := by
  let := CompactCube.standard_off_top ((Fin r → ℂ) →L[ℂ] ℂ) n p hp
  exact (diffeomorphicCubeEquiv c hc A U j hU e he hi hs ht p).injective.subsingleton

theorem finiteOn_diffeomorphic_cube
    (h : NativeFixedIntegration.HasDiffeomorphicCubeChart c hc A U) :
    FiniteOn A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U := by
  obtain ⟨j, hj, e, he, hi, hs, ht⟩ := h
  intro p
  by_cases hp : p = n
  · subst p
    exact (diffeomorphicCubeTopEquiv c hc A U j hj e he hi hs ht).symm.finiteDimensional
  · let := diffeomorphicCube_off_top c hc A U j hj e he hi hs ht p hp
    infer_instance

variable [SigmaCompactSpace M]

theorem finiteOn_finite_diffeomorphic_cover {κ : Type*} (s : Finset κ) (V : κ → Opens M)
    (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s →
      t.inf V = ⊥ ∨ NativeFixedIntegration.HasDiffeomorphicCubeChart c hc A (t.inf V)) :
    FiniteOn A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) (s.sup V) := by
  apply finiteOn_finset A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) s V
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact finiteOn_bot A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)
  · exact finiteOn_diffeomorphic_cube c hc A (t.inf V) he

theorem global_finite_diffeomorphic_cover {κ : Type*} (s : Finset κ) (V : κ → Opens M)
    (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s →
      t.inf V = ⊥ ∨ NativeFixedIntegration.HasDiffeomorphicCubeChart c hc A (t.inf V))
    (hcover : s.sup V = ⊤) (p : ℕ) :
    FiniteDimensional ℂ (Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤ p) := by
  have h := finiteOn_finite_diffeomorphic_cover c hc A s V hgood
  rw [hcover] at h
  exact h p

end ANNS.NativeOpenCompact
