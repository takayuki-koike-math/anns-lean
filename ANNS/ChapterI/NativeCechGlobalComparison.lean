module

public import ANNS.ChapterI.NativeCechGlobalEdge
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # The actual general-manifold flat de Rham-to-Cech-total isomorphism

For any open cover of the manifold, including nontrivial flat coefficients,
this compares the existing global de Rham quotient with the actual signed
total complex in every degree. It also exposes the standard mathlib homology
version on the union of a family of opens.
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
    {κ : Type*} (U : κ → Opens M) [T2Space M] [SigmaCompactSpace M]

def homologyTotalEquiv (m : ℕ) :
    (NativeOpenFlat.complex c hc A (ambient U)).homology m ≃ₗ[ℂ]
      (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m :=
  (NativeOpenFlat.homologyEquiv c hc A (ambient U) m).trans (globalGeneralTotalEquiv c hc A U m)

def globalTotalEquiv (hU : ambient U=⊤) (m : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A m ≃ₗ[ℂ]
      (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m := by
  have H := globalGeneralTotalEquiv c hc A U m
  change NativeOpenFlat.Cohomology c hc A (ambient U) m ≃ₗ[ℂ]
    (signedDiagram c hc A U).total.Cohomology (signedDiagram c hc A U).d_square m at H
  rw [hU] at H
  exact (NativeOpenFlat.topCohomologyEquiv c hc A m).symm.trans H

end ANNS.NativeCechFlat
