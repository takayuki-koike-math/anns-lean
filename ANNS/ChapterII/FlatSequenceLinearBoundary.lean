module

public import ANNS.ChapterII.FlatSequenceScalars
public import ANNS.ChapterII.FlatSequenceOrdinary

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The ordinary connecting map is complex linear. -/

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
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
variable {K T : Type} [Group T] [TopologicalSpace T] {e : CousinData.Cocycle K M T}
    {t : ℕ} [DistribMulAction T (Fin t → ℂ)] [SMulCommClass T ℂ (Fin t → ℂ)]
    [ContinuousSMul T (Fin t → ℂ)]
    (Q : Rect.Hom d e id s t) (he : e.IsFlat)
    (Z : SmoothBundle.AdaptedCenters (E := E) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (h : FiberwiseExact P Q)

attribute [local instance] primalCyclesGroup primalCyclesModule

theorem boundary_scalar (k : ℂ) (q : ℕ) (x : FlatPrimalDeRham.Cohomology e he Z q) :
    boundary P hc hd A D Q he Z h q (k • x) = k • boundary P hc hd A D Q he Z h q x := by
  rw [← map_scale he Z k q x,← map_scale hc A k (q+1)]
  obtain ⟨z,rfl⟩ := (example_3_83 e he Z q).surjective x
  rw [map_ordinary,boundary_comparison,boundary_comparison,map_ordinary]
  have w := short_exact P hc hd A D Q he Z h
  have u := pullSheaf_delta (𝟙 M) w w (coefficient (scale hc k) hc hc A A)
    (coefficient (scale hd k) hd hd D D) (coefficient (scale he k) he he Z Z)
    (coefficient_scale P hc hd A D k) (coefficient_scale Q hd he D Z k) z
  have j : Sheaf.H.map (coefficient (scale hc k) hc hc A A) (q+1) (Comparison.connectingS w q z) =
      Comparison.connectingS w q (Sheaf.H.map (coefficient (scale he k) he he Z Z) q z) := by
    rw [← pullSheaf_map,← pullSheaf_map]
    exact u
  exact congrArg (example_3_83 c hc A (q+1)) j.symm

def boundaryLinear (q : ℕ) :
    FlatPrimalDeRham.Cohomology e he Z q →ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A (q+1) where
  toAddHom := (boundary P hc hd A D Q he Z h q).toAddHom
  map_smul' k x := boundary_scalar P hc hd A D Q he Z h k q x

end ANNS.ChapterII.LocalDeRham.LinearPull
