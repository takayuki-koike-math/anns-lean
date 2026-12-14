module

public import ANNS.ChapterI.NativeCechColumns
public import ANNS.ChapterI.NativeCechParallelEdge

/-! # I.8.54: native de Rham and parallel-section Cech cohomology

For a good cover subordinate to the adapted charts, actual flat-bundle
de Rham cohomology is isomorphic in every degree to the Cech cohomology
of actual parallel sections. Both directions factor through the actual
signed total complex. No exactness or comparison equivalence is assumed.

This is the general-manifold local-system comparison. Ordinary continuous
singular cohomology still requires its separate topological comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (U : κ → Opens M)
    (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))

def parallelTotalEquiv (m : ℕ) : ParallelCohomology c hc A U m ≃ₗ[ℂ]
    (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m :=
  (parallelGradedCohomologyEquiv c hc A U m).trans
    ((signedDiagram c hc A U).edgeComparisonEquiv (signedDiagram_columns c hc A U j hj hU) m)

variable [T2Space M] [SigmaCompactSpace M]

def deRhamCechEquiv (m : ℕ) : NativeOpenFlat.Cohomology c hc A (ambient U) m ≃ₗ[ℂ]
    ParallelCohomology c hc A U m :=
  (globalGeneralTotalEquiv c hc A U m).trans (parallelTotalEquiv c hc A U j hj hU m).symm

theorem deRhamCechEquiv_via_total (m : ℕ) (x : NativeOpenFlat.Cohomology c hc A (ambient U) m) :
    parallelTotalEquiv c hc A U j hj hU m (deRhamCechEquiv c hc A U j hj hU m x)=
      globalGeneralTotalEquiv c hc A U m x :=
  (parallelTotalEquiv c hc A U j hj hU m).apply_symm_apply _

def globalDeRhamCechEquiv (hcover : ambient U=⊤) (m : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A m ≃ₗ[ℂ] ParallelCohomology c hc A U m :=
  (globalTotalEquiv c hc A U hcover m).trans (parallelTotalEquiv c hc A U j hj hU m).symm

end ANNS.NativeCechFlat
