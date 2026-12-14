module

import ANNS.ChapterI.NativeCechAllDegrees
import ANNS.ChapterI.NativeCechParallelEdge

/-! # I.8.54: native de Rham and parallel-section Cech cohomology

For a good cover subordinate to the adapted charts, actual flat-bundle
de Rham cohomology is isomorphic in every degree to the Cech cohomology
of actual parallel sections. Both directions factor through the actual
signed total complex. No exactness or comparison equivalence is assumed.

This is the general-manifold local-system comparison. Ordinary continuous
singular cohomology still requires its separate topological comparison.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

open ANNS
open ANNS.NativeCechFlat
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

-- No global triviality, simple connectedness or finite-cover hypothesis.
example [T2Space M] [SigmaCompactSpace M] (hcover : ambient U=⊤) (m : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A m ≃ₗ[ℂ] ParallelCohomology c hc A U m :=
  globalDeRhamCechEquiv c hc A U j hj hU hcover m

-- The union-of-opens comparison works without a good cover, even for an empty family.
example [T2Space M] [SigmaCompactSpace M] (m : ℕ) :
    NativeOpenFlat.Cohomology c hc A (ambient (fun i : Empty ↦ i.elim)) m ≃ₗ[ℂ]
      (signedDiagram c hc A (fun i : Empty ↦ i.elim)).total.Cohomology
        (signedDiagram c hc A (fun i : Empty ↦ i.elim)).d_square m :=
  globalGeneralTotalEquiv c hc A (fun i : Empty ↦ i.elim) m

-- The positive column primitive is supplied by the library, not by callers.
example (m q : ℕ) (a : Cochain A U (m+1) q)
    (ha : differential A (c.nativePrimalConnection hc A) U (m+1) q a=0) :
    ∃ b : Cochain A U m q,differential A (c.nativePrimalConnection hc A) U m q b=a :=
  column_primitive c hc A U j hj hU m q a ha
