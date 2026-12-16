module

public import ANNS.ChapterII.AbelianSupportsVia
public import ANNS.ChapterII.LocalDRGlobalCech
public import ANNS.ChapterII.LocalDRForgetForms

/-! # ANNS II.3.65, II.3.73. Compactly supported de Rham classes from the underlying sheaf of parallel sections. -/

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
open OrderedCech
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough
local notation "PS" => Parallel.sheaf c hc A
local notation "AHc" => AbelianSupports.H (Supports.compact M)

def parallelCompact (q : ℕ) :
    (Hc M q).obj (flatSheaf c hc A) ≃+ (AHc q).obj PS :=
  AbelianSupports.via (Supports.compact M) _ (parallelIso c hc A) q

def example_3_73_abelian (q : ℕ) :
    (AHc q).obj PS ≃+ CompactDeRham c hc A q :=
  (parallelCompact c hc A q).symm.trans (example_3_73_forms c hc A q).toAddEquiv

theorem parallel_forget (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    (AbelianSupports.discardExt (Supports.compact M) q).app PS (parallelCompact c hc A q x) =
      parallelCohomology c hc A q ((forgetSupport M q).app (flatSheaf c hc A) x) := by
  have h := AbelianSupports.via_discard (Supports.compact M)
    (flatSheaf c hc A) (parallelIso c hc A) q x
  exact h

theorem abelian_forget_forms (q : ℕ) (x : (AHc q).obj PS) :
    example_3_83 c hc A q ((AbelianSupports.discardExt (Supports.compact M) q).app PS x) =
      forgetForms c hc A q (example_3_73_abelian c hc A q x) := by
  obtain ⟨y,rfl⟩ := (parallelCompact c hc A q).surjective x
  rw [parallel_forget,example_3_83_sections,forget_forms,example_3_73_abelian,
    AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.LocalDeRham
