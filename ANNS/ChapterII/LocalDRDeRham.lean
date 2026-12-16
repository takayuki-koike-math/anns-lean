module

public import ANNS.ChapterII.LocalDRCompactForms

/-! # ANNS II.3.65, II.3.73. Sheaf cohomology of flat sections equals de Rham cohomology, with or without compact supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 530000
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

/-- The de Rham side of (85), without any orientability assumption. -/
def example_3_65_forms (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A q :=
  ((forms c hc A).ordinary (forms_resolution c hc A) q).trans
    (NativeOpenFlat.topCohomologyEquiv c hc A q)

def compactD (q : ℕ) : Forms.compact A q →ₗ[ℂ] Forms.compact A (q+1) :=
  (Forms.compactEquiv A (q+1)).toLinearMap.comp
    (((forms c hc A).δc q).comp (Forms.compactEquiv A q).symm.toLinearMap)

theorem compactD_val (q : ℕ) (x : Forms.compact A q) :
    (compactD c hc A q x).val = FlatPrimalDeRham.d c hc A q x.val :=
  Open.globalEquiv_d A (c.nativePrimalConnection hc A)
    ((Open.globalEquiv A q).symm x.val)

theorem compactD_square (q : ℕ) (x : Forms.compact A q) :
    compactD c hc A (q+1) (compactD c hc A q x) = 0 := by
  apply Subtype.ext
  rw [compactD_val,compactD_val,FlatPrimalDeRham.d_square]
  rfl

abbrev CompactDeRham (q : ℕ) :=
  NonnegativeCohomology.Cohomology (C := fun p ↦ ↥(Forms.compact A p))
    (compactD c hc A) (compactD_square c hc A) q

def compactFormComparison (q : ℕ) :
    (forms c hc A).CompactCohomology q ≃ₗ[ℂ] CompactDeRham c hc A q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun p ↦ ↥((forms c hc A).Compact p)) (fun p ↦ ↥(Forms.compact A p))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    ((forms c hc A).δc) ((forms c hc A).sqc)
    (compactD c hc A) (compactD_square c hc A) (fun p ↦ Forms.compactEquiv A p)
    (fun _ _ ↦ rfl) q

/-- Compact supports on the right are the closures of the nonzero fibers,
as verified by `Forms.mem_compact`. -/
def example_3_73_forms (q : ℕ) :
    (Hc M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] CompactDeRham c hc A q :=
  ((forms c hc A).compactlySupported (forms_resolution c hc A) q).trans
    (compactFormComparison c hc A q)

end ANNS.ChapterII.LocalDeRham
