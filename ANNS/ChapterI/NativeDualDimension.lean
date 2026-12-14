module

public import ANNS.ChapterI.FlatDualCohomology
public import ANNS.ChapterI.NativeTopologicalGoodCoverDimension

/-! # Finite-dimensionality of the original dual-coefficient de Rham quotient

The actual dual cocycle and its differential identify the original topological
kernel/image quotient with primal forms of the contragredient bundle. Thus the
finite-good-cover theorem applies to the original quotient used by current
duality. A supplied triangulation is data, not an asserted existence axiom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem nativeDeRham_finite_topological_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (hcover : s.sup U=⊤) (p : ℕ) : FiniteDimensional ℂ (c.nativeDeRham hc A p) := by
  let := NativeFixedIntegration.global_finite_topological_good_cover
    (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
    (c.dualAdaptedCenters hc A) s U hgood hcover p
  exact FiniteDimensional.of_surjective (c.nativeDualPrimalCohomologyEquiv hc A p).symm.toLinearMap
    (c.nativeDualPrimalCohomologyEquiv hc A p).symm.surjective

theorem nativeDeRham_finite_triangulation [CompactSpace M] {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p : ℕ) :
    FiniteDimensional ℂ (c.nativeDeRham hc A p) := by
  let := NativeFixedIntegration.global_finite_triangulation
    (c.dualLinearCocycle (r := r) hc) (c.dualLinearCocycle_flat hc)
    (c.dualAdaptedCenters hc A) T p
  exact FiniteDimensional.of_surjective (c.nativeDualPrimalCohomologyEquiv hc A p).symm.toLinearMap
    (c.nativeDualPrimalCohomologyEquiv hc A p).symm.surjective

theorem nativeDeRham_finite_triangulable [CompactSpace M]
    (h : SimplicialStars.Triangulable M) (p : ℕ) :
    FiniteDimensional ℂ (c.nativeDeRham hc A p) := by
  obtain ⟨κ,⟨T⟩⟩ := h
  exact c.nativeDeRham_finite_triangulation hc A T p

end ANNS.CousinData.Cocycle
