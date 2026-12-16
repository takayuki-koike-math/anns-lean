module

public import ANNS.ChapterII.ParallelLinearOrdinary
public import ANNS.ChapterII.ParallelLinearCompact
public import ANNS.ChapterII.SupportPullLaws

/-! # ANNS II.3.65, II.3.73, II.3.83. Proper pullback with coefficients commutes with forgetting supports. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


open SheafModules.AbelianSupports
variable (hf' : IsProperMap f)

theorem forget (q : ℕ) (x : CompactDeRham c hc A q) :
    ordinaryH P hc hd A D hf q (forgetForms c hc A q x) =
      forgetForms d hd D q (compactH P hc hd A D hf hf' q x) := by
  obtain ⟨y,rfl⟩ := (example_3_73_abelian c hc A q).surjective x
  rw [← abelian_forget_forms,ordinary,compact,← abelian_forget_forms,pull_discard]

theorem compact_proper (q : ℕ) (x : (LocalDeRham.Hc M q).obj (flatSheaf c hc A)) :
    compactH P hc hd A D hf hf' q (example_3_73_forms c hc A q x) =
      example_3_73_abelian d hd D q (supportedPull f (pulls_compact f hf')
        (parallel P hc hd A D hf) q (parallelCompact c hc A q x)) := by
  have k := compact P hc hd A D hf hf' q (parallelCompact c hc A q x)
  rw [example_3_73_abelian,AddEquiv.trans_apply,AddEquiv.symm_apply_apply] at k
  exact k

theorem all_sections (q : ℕ) (x : (LocalDeRham.H M q).obj (flatSheaf c hc A)) :
    ordinaryH P hc hd A D hf q (example_3_65_forms c hc A q x) =
      example_3_83 d hd D q (pullSheaf f (parallel P hc hd A D hf) q
        (parallelCohomology c hc A q x)) := by
  rw [← example_3_83_sections,ordinary]

end ANNS.ChapterII.LocalDeRham.LinearPull
