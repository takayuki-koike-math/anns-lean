module

public import ANNS.ChapterII.FlatSequenceCycles
public import ANNS.ChapterII.ParallelLinearForget

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Complex linearity in the coefficient map on ordinary de Rham cohomology. -/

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


attribute [local instance] primalCyclesGroup primalCyclesModule

def ordinaryLinear (q : ℕ) : Rect.Hom c d f r s →ₗ[ℂ]
    (FlatPrimalDeRham.Cohomology c hc A q →ₗ[ℂ] FlatPrimalDeRham.Cohomology d hd D q) where
  toFun P := ordinaryH P hc hd A D hf q
  map_add' P Q := by
    apply LinearMap.ext
    intro x
    exact cohomology_add (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
      (FlatPrimalDeRham.d d hd D) (FlatPrimalDeRham.d_square d hd D)
      (globalForms P hc hd A D hf) (globalForms_d P hc hd A D hf)
      (globalForms Q hc hd A D hf) (globalForms_d Q hc hd A D hf)
      (globalForms (P+Q) hc hd A D hf) (globalForms_d (P+Q) hc hd A D hf) q
      (globalForms_add P hc hd A D hf Q q) x
  map_smul' k P := by
    apply LinearMap.ext
    intro x
    exact cohomology_smul (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
      (FlatPrimalDeRham.d d hd D) (FlatPrimalDeRham.d_square d hd D)
      (globalForms P hc hd A D hf) (globalForms_d P hc hd A D hf)
      (globalForms (k • P) hc hd A D hf) (globalForms_d (k • P) hc hd A D hf) k q
      (globalForms_smul P hc hd A D hf k q) x

end ANNS.ChapterII.LocalDeRham.LinearPull
