module

public import ANNS.ChapterII.InfinityCoefficients
public import ANNS.ChapterII.LocalDRForgetForms
public import ANNS.ChapterII.OpenMVForms

/-! # ANNS II.3.72–73. Restrictions and the connecting map for ordinary and compact de Rham classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 98000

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
open CompactSequence (outside reverse)

abbrev FormsAtInfinity (q : ℕ) := (forms c hc A).AtInfinity q

def formsAtInfinity (q : ℕ) :
    EndH (flatSheaf c hc A) q ≃ₗ[ℂ] FormsAtInfinity c hc A q :=
  (forms c hc A).endCompare (forms_resolution c hc A) q

def formLeg (C : Compacts M) (q : ℕ) :
    NativeOpenFlat.Cohomology c hc A (outside C) q →ₗ[ℂ] FormsAtInfinity c hc A q :=
  (forms c hc A).endLeg C q

def formGerm (q : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A q →ₗ[ℂ] FormsAtInfinity c hc A q :=
  ((forms c hc A).germ q).comp (topCohomologyEquiv c hc A q).symm.toLinearMap

local instance compactCyclesGroup (q : ℕ) :
    AddCommGroup (NonnegativeCohomology.cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q) :=
  Submodule.addCommGroup (R := ℂ) (M := ↥(Forms.compact A q))
    (NonnegativeCohomology.cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q)

local instance compactCyclesModule (q : ℕ) :
    Module ℂ (NonnegativeCohomology.cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q) :=
  (NonnegativeCohomology.cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q).module

def formBoundary (q : ℕ) :
    FormsAtInfinity c hc A q →ₗ[ℂ] CompactDeRham c hc A (q+1) :=
  (compactFormComparison c hc A (q+1)).toLinearMap.comp
    ((forms c hc A).endBoundary (forms_resolution c hc A) q)

omit [SigmaCompactSpace M] in
theorem formGerm_eq (C : Compacts M) (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    formGerm c hc A q x = formLeg c hc A C q (cohomologyRestriction c hc A (outside C) ⊤
      le_top q ((topCohomologyEquiv c hc A q).symm x)) :=
  (forms c hc A).germ_eq C q _

theorem formGerm_compare (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    formGerm c hc A q (example_3_65_forms c hc A q x) =
      formsAtInfinity c hc A q (toEnd q x) := by
  change (forms c hc A).germ q ((topCohomologyEquiv c hc A q).symm
    (topCohomologyEquiv c hc A q ((forms c hc A).ordinary (forms_resolution c hc A) q x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ((forms c hc A).germ_compare (forms_resolution c hc A) q x).symm

theorem formBoundary_compare (q : ℕ) (y : EndH (flatSheaf c hc A) q) :
    formBoundary c hc A q (formsAtInfinity c hc A q y) =
      example_3_73_forms c hc A (q+1) (endConnecting q y) :=
  congrArg (compactFormComparison c hc A (q+1))
    ((forms c hc A).endBoundary_compare (forms_resolution c hc A) q y)

end ANNS.ChapterII.LocalDeRham.OpenFlat
