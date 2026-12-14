import ANNS.ChapterI.NativeTriangulatedCurrentDimension

/-! General open subsets and actual triangulations, with nontrivial ambient flat coefficients. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
open ANNS Bundle TopologicalSpace
open scoped ContDiff Manifold

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G] [DistribMulAction G (Fin r → ℂ)]
    [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ)
      (c.NativeFiber (F := Fin r → ℂ) hc)) (U : Opens M)

-- No simply-connectedness of M and no adapted-chart containment of U.
example [ContractibleSpace U] (p : ℕ) (α : BundleConnection.Primal.Open.Space A U (p+1))
    (hα : NativeOpenFlat.d c hc A U (p+1) α=0) :
    ∃ β,NativeOpenFlat.d c hc A U p β=α :=
  NativeOpenFlat.contractible_primitive c hc A U p α hα

example [ContractibleSpace U] : Module.finrank ℂ (NativeOpenFlat.Cohomology c hc A U 0)=r :=
  NativeOpenFlat.contractible_finrank_zero c hc A U

-- Compactness supplies the finite open-star cover; it is not an extra input.
example [CompactSpace M] {κ : Type*} (T : SimplicialStars.Triangulation M κ) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) :=
  NativeFixedIntegration.global_finite_triangulation c hc A T p

-- The noncompact case gives an actual finite-cohomology neighborhood of each compact set.
example {κ : Type*} (T : SimplicialStars.Triangulation M κ) {S : Set M} (hS : IsCompact S) :
    ∃ W : Opens M,S ⊆ W ∧ NativeFixedIntegration.FiniteOn c hc A W :=
  NativeFixedIntegration.exists_finite_cohomology_neighborhood c hc A T hS

example [CompactSpace M] {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n p) :=
  NativeFixedIntegration.compact_current_finite_triangulation c hc A O K T p q h
