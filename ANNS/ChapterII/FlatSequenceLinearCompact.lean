module

public import ANNS.ChapterII.FlatSequenceInduced
public import ANNS.ChapterII.FlatSequenceCycles
public import ANNS.ChapterII.ParallelLinearForget
public import ANNS.ChapterII.InfinityForms

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Complex linearity in the coefficient map on compactly supported de Rham cohomology. -/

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
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096
variable (hp : IsProperMap f)

def compactLinear (q : ℕ) : Rect.Hom c d f r s →ₗ[ℂ]
    (CompactDeRham c hc A q →ₗ[ℂ] CompactDeRham d hd D q) :=
  @inducedLinear (fun p ↦ ↥(Forms.compact A p)) (fun p ↦ ↥(Forms.compact D p))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (compactD c hc A) (compactD_square c hc A) (compactD d hd D) (compactD_square d hd D)
    (Rect.Hom c d f r s) _ _
    (fun P ↦ compactForms P hc hd A D hf hp) (fun P ↦ compactForms_d P hc hd A D hf hp) q
    (fun P Q z ↦ Subtype.ext (globalForms_add P hc hd A D hf Q q z.val))
    (fun k P z ↦ Subtype.ext (globalForms_smul P hc hd A D hf k q z.val))

end ANNS.ChapterII.LocalDeRham.LinearPull
