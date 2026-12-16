module

public import ANNS.ChapterII.ParallelLinearContinuous

/-! # ANNS II.3.65, II.3.73, II.3.83. Linear transport on sections over opens. -/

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

def transport (U : Opens M) :
    Parallel.sectionGroup c hc A U →ₗ[ℂ] Parallel.sectionGroup d hd D (pre f U) where
  toFun z := (transport_exists P hc hd A D U z).exists.choose
  map_add' z w := by
    apply value_ext hd D
    intro y hy
    rw [map_add,(transport_exists P hc hd A D U z).exists.choose_spec _ hy,
      (transport_exists P hc hd A D U w).exists.choose_spec _ hy,
      (transport_exists P hc hd A D U (z+w)).exists.choose_spec _ hy,map_add,map_add]
  map_smul' k z := by
    apply value_ext hd D
    intro y hy
    rw [RingHom.id_apply,map_smul,(transport_exists P hc hd A D U z).exists.choose_spec _ hy,
      (transport_exists P hc hd A D U (k • z)).exists.choose_spec _ hy,map_smul,map_smul]

omit [T2Space M] [SigmaCompactSpace M] in
theorem transport_value {U : Opens M} (z : Parallel.sectionGroup c hc A U)
    {y : N} (hy : y ∈ pre f U) :
    value hd D (pre f U) y (transport P hc hd A D U z) = P.val y (value hc A U (f y) z) :=
  (transport_exists P hc hd A D U z).exists.choose_spec _ hy

omit [T2Space M] [SigmaCompactSpace M] in
theorem transport_restrict {U V : Opens M} (i : V ≤ U) (z : Parallel.sectionGroup c hc A U) :
    transport P hc hd A D V (Parallel.restriction c hc A i z) =
      Parallel.restriction d hd D (Comparison.BaseMap.mono f i) (transport P hc hd A D U z) := by
  apply value_ext hd D
  intro y hy
  rw [value_restrict hd D _ _ hy,transport_value _ _ _ _ _ _ hy,
    transport_value _ _ _ _ _ _ (Comparison.BaseMap.mono f i hy),
    value_restrict hc A i z (show f y ∈ V from hy)]

end ANNS.ChapterII.LocalDeRham.LinearPull
