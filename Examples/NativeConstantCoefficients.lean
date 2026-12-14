import ANNS.ChapterI.NativeIdentityOpenCoverComparison

/-! A general manifold with a supplied chart-subordinate good cover.
Both the small and ordinary singular targets use the actual complexes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace
open scoped ContDiff Manifold

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : ANNS.CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : ANNS.SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ)
      (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),
      (ANNS.NativeCechForms.intersection U t : Set M).Nonempty →
        ContractibleSpace (ANNS.NativeCechForms.intersection U t))

example (hcover : ANNS.NativeCechForms.ambient U=⊤) (q : ℕ) :
    ANNS.FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
      ANNS.SimplicialCochains.Cohomology
        (ANNS.SmallSingular.cover M (fun i ↦ (U i : Set M)) : SSet) ℂ q :=
  ANNS.NativeIdentityFlat.globalDeRhamSmallSingularScalarEquiv c hc A ht U j hj hU hcover q

example (V W : Opens M) (h : V ≤ W) (v : Fin 1 → ℂ) :
    ANNS.BundleConnection.Primal.Open.restriction A V W h
        (ANNS.NativeIdentityFlat.constantForm c hc A ht W v)=
      ANNS.NativeIdentityFlat.constantForm c hc A ht V v :=
  ANNS.NativeIdentityFlat.restriction_constant c hc A ht V W h v

example (hcover : ANNS.NativeCechForms.ambient U=⊤) (q : ℕ) :
    ANNS.FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
      ANNS.AlgebraicTopology.SingularCohomology M ℂ q :=
  ANNS.NativeIdentityFlat.globalDeRhamOrdinaryScalarEquiv c hc A ht U j hj hU hcover q
