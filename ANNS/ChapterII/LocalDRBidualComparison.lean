module

public import ANNS.ChapterII.LocalDRBidual

/-! # ANNS II.3.65, II.3.73. The Chapter I test-space realization of compact de Rham cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

abbrev dualD (p : ℕ) := NativeOpenCompact.d (dualCenters c hc A) ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (dualCenters c hc A)) ⊤ p

theorem testEquiv_d (p : ℕ) (s : tests c hc A p) :
    testEquiv c hc A (p+1) (dualD c hc A p s) =
      compactD c hc A p (testEquiv c hc A p s) := by
  apply Subtype.ext
  rw [compactD_val]
  exact c.fromBidualForms_d hc A p s.val

abbrev testCohomology (p : ℕ) :=
  NativeOpenCompact.Cohomology (dualCenters c hc A) ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (dualCenters c hc A))
    ((c.dualLinearCocycle (r := r) hc).nativeConnection_parallel (c.dualLinearCocycle_flat hc) (dualCenters c hc A)) ⊤ p

def bidualComparison (q : ℕ) : testCohomology c hc A q ≃ₗ[ℂ] CompactDeRham c hc A q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun p ↦ tests c hc A p) (fun p ↦ ↥(Forms.compact A p))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (dualD c hc A)
    (NativeOpenCompact.d_square (dualCenters c hc A) ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (dualCenters c hc A))
      ((c.dualLinearCocycle (r := r) hc).nativeConnection_parallel (c.dualLinearCocycle_flat hc) (dualCenters c hc A)) ⊤)
    (compactD c hc A) (compactD_square c hc A)
    (testEquiv c hc A) (testEquiv_d c hc A) q

def example_3_73_tests (q : ℕ) :
    (Hc M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] testCohomology c hc A q :=
  (example_3_73_forms c hc A q).trans (bidualComparison c hc A q).symm

end ANNS.ChapterII.LocalDeRham
