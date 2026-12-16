module

public import ANNS.ChapterII.ParallelLinearSmoothArrow
public import ANNS.ChapterII.ParallelLinearLaws

/-! # ANNS II.3.65, II.3.73, II.3.83. Naturality for all morphisms of local systems over a smooth base map. -/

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
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M}
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
    (a : Arrows hc hd A D f)
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough

open SheafModules.AbelianSupports

theorem ordinary_recover (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q) :
    ordinaryH (recover hc hd A D a) hc hd A D hf q (example_3_83 c hc A q x) =
      example_3_83 d hd D q (pullSheaf f (underlying hc hd A D a) q x) := by
  rw [ordinary,parallel_recover]

theorem cech_recover (q : ℕ) (x : Comparison.Global (Parallel.sheaf c hc A) q) :
    ordinaryH (recover hc hd A D a) hc hd A D hf q (example_3_83_cech c hc A q x) =
      example_3_83_cech d hd D q (pullGlobal f (underlying hc hd A D a) q x) := by
  rw [global_cech,parallel_recover]

theorem compact_recover (hf' : IsProperMap f) (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    compactH (recover hc hd A D a) hc hd A D hf hf' q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q
        (supportedPull f (pulls_compact f hf') (underlying hc hd A D a) q x) := by
  rw [compact,parallel_recover]

/-- Pointwise computation of the map on arbitrary-degree forms from a sheaf morphism. -/
theorem globalForms_recover (q : ℕ) (η : BundleConnection.Primal.Forms A q)
    (y : N) (v : Fin q → TangentSpace 𝓘(ℝ,F) y) :
    (globalForms (recover hc hd A D a) hc hd A D hf q η).val y v =
      fiber hc hd A D a y (show Fin r → ℂ from η.val (f y)
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y ∘ v)) :=
  globalForms_apply _ hc hd A D hf q η y v

end ANNS.ChapterII.LocalDeRham.LinearPull
