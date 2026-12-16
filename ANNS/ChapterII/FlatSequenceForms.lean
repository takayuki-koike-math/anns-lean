module

public import ANNS.ChapterII.ParallelLinearForms
public import ANNS.ChapterII.FlatSequenceHomogeneous

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The pullback on forms is linear in the parallel coefficient map. -/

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


omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem globalForms_smul (k : ℂ) (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    globalForms (k • P) hc hd A D hf q a = k • globalForms P hc hd A D hf q a := by
  apply Subtype.ext
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  change (globalForms (k • P) hc hd A D hf q a).val y v = k • (globalForms P hc hd A D hf q a).val y v
  rw [globalForms_apply,globalForms_apply]
  rfl

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem globalForms_add (Q : Rect.Hom c d f r s) (q : ℕ) (a : BundleConnection.Primal.Forms A q) :
    globalForms (P+Q) hc hd A D hf q a = globalForms P hc hd A D hf q a +
      globalForms Q hc hd A D hf q a := by
  apply Subtype.ext
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  change (globalForms (P+Q) hc hd A D hf q a).val y v =
    (globalForms P hc hd A D hf q a).val y v + (globalForms Q hc hd A D hf q a).val y v
  rw [globalForms_apply,globalForms_apply,globalForms_apply]
  rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
