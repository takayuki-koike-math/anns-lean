module

public import ANNS.ChapterII.ParallelLinearEquivalence

/-! # ANNS II.3.65, II.3.73, II.3.83. The bijection for coefficient morphisms is complex linear. -/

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

theorem arrow_add (Q : Rect.Hom c d f r s) :
    arrow (P+Q) hc hd A D = arrow P hc hd A D + arrow Q hc hd A D := by
  apply arrows_ext hc hd A D
  intro U z
  change component hc hd A D (arrow (P+Q) hc hd A D) U z =
    sections hd D (pre f U) ((arrow P hc hd A D).hom.app (op U) ((sections hc A U).symm z) +
      (arrow Q hc hd A D).hom.app (op U) ((sections hc A U).symm z))
  rw [map_add]
  change _ = component hc hd A D (arrow P hc hd A D) U z +
    component hc hd A D (arrow Q hc hd A D) U z
  rw [component_arrow,component_arrow,component_arrow]
  apply value_ext hd D
  intro y hy
  rw [map_add,transport_value _ _ _ _ _ _ hy,transport_value _ _ _ _ _ _ hy,
    transport_value _ _ _ _ _ _ hy]
  rfl

theorem arrow_smul (k : ℂ) :
    arrow (k • P) hc hd A D = k • arrow P hc hd A D := by
  apply arrows_ext hc hd A D
  intro U z
  change component hc hd A D (arrow (k • P) hc hd A D) U z =
    sections hd D (pre f U) (k • (arrow P hc hd A D).hom.app (op U) ((sections hc A U).symm z))
  rw [map_smul]
  change _ = k • component hc hd A D (arrow P hc hd A D) U z
  rw [component_arrow,component_arrow]
  apply value_ext hd D
  intro y hy
  rw [map_smul,transport_value _ _ _ _ _ _ hy,transport_value _ _ _ _ _ _ hy]
  rfl

def homLinearEquiv (f : N ⟶ M) :
    Rect.Hom c d f r s ≃ₗ[ℂ] Arrows hc hd A D f where
  toEquiv := homEquiv hc hd A D f
  map_add' P Q := arrow_add P hc hd A D Q
  map_smul' k P := arrow_smul P hc hd A D k

end ANNS.ChapterII.LocalDeRham.LinearPull
