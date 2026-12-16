module

public import ANNS.ChapterII.ParallelLinearArrow

/-! # ANNS II.3.65, II.3.73, II.3.83. Morphisms of local systems are exactly the parallel fiber maps. -/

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

theorem recover_arrow : recover hc hd A D (arrow P hc hd A D) = P := by
  apply Subtype.ext
  funext y
  apply LinearMap.ext
  intro v
  obtain ⟨U,hu,_,hU⟩ := shrink E ⊤ (f y) trivial
  obtain ⟨z,hz⟩ := (valueEquiv hc A hu).surjective v
  change value hc A U (f y) z = v at hz
  rw [← hz,recover_value _ _ _ _ _ (y := y) hu,component_arrow,transport_value _ _ _ _ _ _ hu]

theorem arrow_recover (a : Arrows hc hd A D f) : arrow (recover hc hd A D a) hc hd A D = a := by
  apply arrows_ext hc hd A D
  intro U z
  rw [component_arrow]
  apply value_ext hd D
  intro y hy
  rw [transport_value _ _ _ _ _ _ hy,recover_value _ _ _ _ _ (y := y) (U := U) hy]

/-- All morphisms of the two local systems over a continuous base map, without choosing gauges. -/
def homEquiv (f : N ⟶ M) :
    Rect.Hom c d f r s ≃ Arrows hc hd A D f where
  toFun P := arrow P hc hd A D
  invFun := recover hc hd A D
  left_inv P := recover_arrow P hc hd A D
  right_inv a := arrow_recover hc hd A D a

/-- Equivalently, morphisms on the source space from the actual inverse image sheaf. -/
def inverseEquiv (f : N ⟶ M) : Rect.Hom c d f r s ≃
    ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).obj (system hc A) ⟶ system hd D) :=
  (homEquiv hc hd A D f).trans
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).homEquiv _ _).symm

end ANNS.ChapterII.LocalDeRham.LinearPull
