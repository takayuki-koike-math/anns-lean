module

public import ANNS.ChapterII.InfinityForms
public import ANNS.ChapterII.InfinityTransport

/-! # ANNS II.3.72–73. Long exact sequence for de Rham classes, including degree zero. -/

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
open CompactSequence (outside reverse)

attribute [local instance] compactCyclesGroup compactCyclesModule

theorem proposition_3_72_forms :
    Function.Injective (forgetForms c hc A 0) ∧ ∀ q : ℕ,
    Function.Exact (forgetForms c hc A q) (formGerm c hc A q) ∧
    Function.Exact (formGerm c hc A q) (formBoundary c hc A q) ∧
    Function.Exact (formBoundary c hc A q) (forgetForms c hc A (q+1)) := by
  refine ⟨injective_comparison (example_3_73_forms c hc A 0) (example_3_65_forms c hc A 0)
    _ (fun a ↦ (forget_forms c hc A 0 a).symm),fun q ↦ ?_⟩
  exact ⟨exact_comparison q (example_3_73_forms c hc A q)
      (example_3_65_forms c hc A q) (formsAtInfinity c hc A q)
      _ _ (fun a ↦ (forget_forms c hc A q a).symm) (formGerm_compare c hc A q),
    exact_end q (example_3_65_forms c hc A q)
      (formsAtInfinity c hc A q) (example_3_73_forms c hc A (q+1))
      _ _ (formGerm_compare c hc A q) (formBoundary_compare c hc A q),
    exact_compact q (formsAtInfinity c hc A q)
      (example_3_73_forms c hc A (q+1)) (example_3_65_forms c hc A (q+1))
      _ _ (formBoundary_compare c hc A q) (fun a ↦ (forget_forms c hc A (q+1) a).symm)⟩

theorem compact_forms_iff (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    (∃ z, forgetForms c hc A q z = x) ↔
      ∃ C : Compacts M, cohomologyRestriction c hc A (outside C) ⊤ le_top q
        ((topCohomologyEquiv c hc A q).symm x) = 0 := by
  have he := ((proposition_3_72_forms c hc A).2 q).1 x
  exact he.symm.trans ((forms c hc A).germ_vanishes q ((topCohomologyEquiv c hc A q).symm x))

end ANNS.ChapterII.LocalDeRham.OpenFlat
