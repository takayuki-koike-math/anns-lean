module

public import ANNS.ChapterII.ParallelLinearEquivalence

/-! # ANNS II.3.65, II.3.73, II.3.83. Forget scalars on a map of local systems and recover its effect on abelian sections. -/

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

def underlying : Parallel.sheaf c hc A ⟶ (push f).obj (Parallel.sheaf d hd D) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (component hc hd A D a U.unop).toAddMonoidHom
    naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _ (component_restrict hc hd A D a i.unop.le) }

theorem underlying_injective :
    Function.Injective (underlying hc hd A D (f := f)) := by
  intro b g h
  apply arrows_ext hc hd A D
  intro U z
  exact congrArg (fun t : Parallel.sheaf c hc A ⟶ (push f).obj (Parallel.sheaf d hd D) ↦
    t.hom.app (op U) z) h

end ANNS.ChapterII.LocalDeRham.LinearPull
