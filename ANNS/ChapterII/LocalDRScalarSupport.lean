module

public import ANNS.ChapterII.LocalDRDeRham
public import ANNS.ChapterI.NativeIdentityScalarDifferential
public import ANNS.ChapterI.ManifoldCompactDeRham

/-! # ANNS II.3.65, II.3.73. Trivializing a flat line preserves the actual support of each form. -/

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
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (L : CompactExhaustion M)

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

omit [T2Space M] [SigmaCompactSpace M] in
theorem scalar_nonzero_iff (p : ℕ) (η : BundleConnection.Primal.Forms A p) (x : M) :
    (D.formCover (Fin p)).glue (scalarFormsEquiv c hc A ht D p η) x ≠ 0 ↔ η.val x ≠ 0 := by
  have he : ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)
      ((D.formCover (Fin p)).glue (scalarFormsEquiv c hc A ht D p η) x) =
      ScalarPrimalForms.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) (η.val x) :=
    congrFun (scalarForm_toScalarForm c hc A ht D η) x
  exact not_congr (by
    rw [← (ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).map_eq_zero_iff,
      he]
    exact (ScalarPrimalForms.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).map_eq_zero_iff)

theorem scalar_compact_iff (p : ℕ) (η : BundleConnection.Primal.Forms A p) :
    scalarFormsEquiv c hc A ht D p η ∈ (D.formCover (Fin p)).compactSections ↔
      η ∈ Forms.compact A p := by
  rw [SmoothBundle.CoordinateCover.mem_compactSections_iff,Forms.mem_compact]
  have he : {x | (D.formCover (Fin p)).glue (scalarFormsEquiv c hc A ht D p η) x ≠ 0} =
      {x | η.val x ≠ 0} := Set.ext (scalar_nonzero_iff c hc A ht D p η)
  exact iff_of_eq (congrArg (fun S : Set M ↦ IsCompact (closure S)) he)

def scalarCompactForms (p : ℕ) :
    Forms.compact A p ≃ₗ[ℂ] ManifoldCompactDeRham.Space D L p where
  toFun η := ⟨scalarFormsEquiv c hc A ht D p η.val,
    (scalar_compact_iff c hc A ht D p η.val).mpr η.property⟩
  invFun f := ⟨(scalarFormsEquiv c hc A ht D p).symm f.val,by
    rw [← scalar_compact_iff c hc A ht D,LinearEquiv.apply_symm_apply]
    exact f.property⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem scalarCompactForms_d (p : ℕ) (η : Forms.compact A p) :
    scalarCompactForms c hc A ht D L (p+1) (compactD c hc A p η) =
      ManifoldCompactDeRham.d D L p (scalarCompactForms c hc A ht D L p η) := by
  apply Subtype.ext
  change scalarFormsEquiv c hc A ht D (p+1) (compactD c hc A p η).val =
    ManifoldDeRham.d D p (scalarFormsEquiv c hc A ht D p η.val)
  rw [compactD_val,scalarFormsEquiv_d]

end ANNS.ChapterII.LocalDeRham
