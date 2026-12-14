module

public import ANNS.ChapterI.NativeIdentityScalarDifferential
public import ANNS.ChapterI.NativeIdentityOpenCoverComparison

/-! # Original scalar de Rham cohomology and ordinary singular cohomology

This comparison uses the original chart-defined scalar smooth forms on an
arbitrary manifold. The scalar and native adapted covers may differ. The
remaining geometric hypothesis is an explicitly supplied chart-subordinate
good open cover; no subdivision or cohomology comparison is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))
    (hcover : ambient U=⊤)

def originalScalarOrdinaryEquiv (q : ℕ) : ManifoldDeRham.Cohomology D q ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ q :=
  (scalarCohomologyEquiv c hc A ht D q).symm.trans
    (globalDeRhamOrdinaryScalarEquiv c hc A ht U j hj hU hcover q)

theorem originalScalarOrdinaryEquiv_native (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    originalScalarOrdinaryEquiv c hc A ht D U j hj hU hcover q
      (scalarCohomologyEquiv c hc A ht D q x)=
        globalDeRhamOrdinaryScalarEquiv c hc A ht U j hj hU hcover q x := by
  change globalDeRhamOrdinaryScalarEquiv c hc A ht U j hj hU hcover q
    ((scalarCohomologyEquiv c hc A ht D q).symm (scalarCohomologyEquiv c hc A ht D q x))=_
  rw [LinearEquiv.symm_apply_apply]

theorem originalScalarOrdinaryEquiv_restriction (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    SmallSingular.ordinaryRestriction M (fun i ↦ (U i : Set M)) ℂ q
      (originalScalarOrdinaryEquiv c hc A ht D U j hj hU hcover q x)=
        globalDeRhamSmallSingularScalarEquiv c hc A ht U j hj hU hcover q
          ((scalarCohomologyEquiv c hc A ht D q).symm x) :=
  globalDeRhamOrdinaryScalarEquiv_restriction c hc A ht U j hj hU hcover q _

end ANNS.NativeIdentityFlat
