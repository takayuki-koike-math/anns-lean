module

import ANNS.ChapterI.NativeCechFlatNaturality

/-! # I.8.54: naturality and refinement-choice independence in every degree

Both edges use actual native restrictions. The comparison therefore
commutes with refinement, and the induced parallel-section Cech map on
good covers is independent of the refinement index choices. No compatible
partitions, primitives, or local frames are supplied as inputs.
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
open ANNS.NativeCechForms
open ANNS.NativeCechForms.Refinement
open BundleConnection.Primal NativeCechFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ τ : Type*} {U : κ → Opens M} {V : τ → Opens M} (R : Refinement U V)
    (jU : κ → A.Index) (hjU : ∀ i,(U i : Set M) ⊆ (A.chart (jU i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t))
    (jV : τ → A.Index) (hjV : ∀ i,(V i : Set M) ⊆ (A.chart (jV i)).source)
    (hV : ∀ q (t : Fin (q+1) → τ),(intersection V t : Set M).Nonempty →
      ContractibleSpace (intersection V t))

variable [T2Space M] [SigmaCompactSpace M]

-- Changing the refinement index choices does not change any induced cohomology map.
example (S : Refinement U V) (m : ℕ) :
    R.parallelCohomology c hc A m=S.parallelCohomology c hc A m :=
  R.parallelCohomology_independent_goodCover c hc A jU hjU hU jV hjV hV S m

example (m : ℕ) (a : NativeOpenFlat.Cohomology c hc A (ambient U) m) :
    R.parallelCohomology c hc A m (deRhamCechEquiv c hc A U jU hjU hU m a)=
      deRhamCechEquiv c hc A V jV hjV hV m (R.globalCohomology c hc A m a) :=
  R.deRhamCech_natural c hc A jU hjU hU jV hjV hV m a
