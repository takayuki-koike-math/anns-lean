module

public import ANNS.ChapterII.FlatTransportGlobal

/-! # ANNS II.3.65, II.3.73, II.3.83. Isomorphisms of both de Rham complexes with their intrinsic supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
variable [T2Space M] [SigmaCompactSpace M]

def ordinaryH (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ]
    FlatPrimalDeRham.Cohomology d hd D q :=
  NonnegativeCohomology.cohomologyEquiv (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (FlatPrimalDeRham.d d hd D) (FlatPrimalDeRham.d_square d hd D) (globalForms P hc hd A D)
    (globalForms_d P hc hd A D) q

theorem compact_iff (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    globalForms P hc hd A D q a ∈ Forms.compact D q ↔ a ∈ Forms.compact A q := by
  rw [Forms.mem_compact,Forms.mem_compact,support]

def compactForms (p : ℕ) :
    Forms.compact A p ≃ₗ[ℂ] Forms.compact D p where
  toFun η := ⟨globalForms P hc hd A D p η.val,
    (compact_iff P hc hd A D p η.val).mpr η.property⟩
  invFun f := ⟨(globalForms P hc hd A D p).symm f.val,by
    rw [← compact_iff P hc hd A D,LinearEquiv.apply_symm_apply]
    exact f.property⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem compactForms_d (p : ℕ) (η : Forms.compact A p) :
    compactForms P hc hd A D (p+1) (compactD c hc A p η) =
      compactD d hd D p (compactForms P hc hd A D p η) := by
  apply Subtype.ext
  rw [compactD_val]
  change globalForms P hc hd A D (p+1) (compactD c hc A p η).val =
    FlatPrimalDeRham.d d hd D p (globalForms P hc hd A D p η.val)
  rw [compactD_val,globalForms_d]

def compactH (q : ℕ) : CompactDeRham c hc A q ≃ₗ[ℂ]
    CompactDeRham d hd D q :=
  @NonnegativeCohomology.cohomologyEquiv
    (fun p ↦ ↥(Forms.compact A p)) (fun p ↦ ↥(Forms.compact D p))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (compactD c hc A) (compactD_square c hc A)
    (compactD d hd D) (compactD_square d hd D)
    (compactForms P hc hd A D) (compactForms_d P hc hd A D) q

end ANNS.ChapterII.LocalDeRham.Change
