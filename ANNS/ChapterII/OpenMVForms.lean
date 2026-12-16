module

public import ANNS.ChapterII.OpenMVBoundary
public import ANNS.ChapterII.LocalDRDeRham
public import ANNS.ChapterI.NativeFlatQuotientNaturality

/-! # ANNS II.3.65–67. Cohomology on actual open subspaces with arbitrary flat coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open Diagram
open NativeOpenFlat
set_option maxRecDepth 4096
variable {U V W : Opens M}

/-- Derived cohomology of the restriction of the sheaf of parallel sections,
viewed as a complex vector space. -/
abbrev SheafH (U : Opens M) (q : ℕ) :=
  (OpenH U q).obj (flatSheaf c hc A)

def localForms (U : Opens M) (q : ℕ) :
    SheafH c hc A U q ≃ₗ[ℂ] NativeOpenFlat.Cohomology c hc A U q :=
  (forms c hc A).localCompare (forms_resolution c hc A) U q

def globalForms (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] NativeOpenFlat.Cohomology c hc A ⊤ q :=
  (forms c hc A).ordinary (forms_resolution c hc A) q

theorem globalForms_eq (q : ℕ) :
    (globalForms c hc A q).trans (topCohomologyEquiv c hc A q) = example_3_65_forms c hc A q := rfl

theorem forms_restrict (i : V ≤ U) (q : ℕ) (x : SheafH c hc A U q) :
    localForms c hc A V q (localRes i q x) =
      cohomologyRestriction c hc A V U i q (localForms c hc A U q x) :=
  (forms c hc A).local_restrict (forms_resolution c hc A) i q x

theorem forms_global (V : Opens M) (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    localForms c hc A V q (globalRes V q x) =
      cohomologyRestriction c hc A V ⊤ le_top q (globalForms c hc A q x) :=
  (forms c hc A).global_restrict (forms_resolution c hc A) V q x

theorem forms_global_top (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    localForms c hc A ⊤ q (globalRes ⊤ q x) = globalForms c hc A q x := by
  rw [forms_global,cohomologyRestriction_refl]

def whole (W : Opens M) (h : W = ⊤) (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] NativeOpenFlat.Cohomology c hc A W q := by
  subst W
  exact globalForms c hc A q

theorem whole_apply (W : Opens M) (h : W = ⊤) (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    whole c hc A W h q x =
      cohomologyRestriction c hc A W ⊤ le_top q (globalForms c hc A q x) := by
  subst W
  rw [cohomologyRestriction_refl]
  rfl

end ANNS.ChapterII.LocalDeRham.OpenFlat
