module

public import ANNS.ChapterII.ParallelLinearGerms
public import ANNS.ChapterII.ParallelLinearUnderlying

/-! # ANNS II.3.65, II.3.73, II.3.83. Compute the adjoint morphism of sheaves at every stalk. -/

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

open TopCat.Presheaf

def onInverse : (inv f).obj (Parallel.sheaf c hc A) ⟶ Parallel.sheaf d hd D :=
  adjoint f (underlying hc hd A D a)

theorem adjoint_value (y : N) (z : stalkGroup hc A (f y)) :
    stalkValue hd D y ((stalkFunctor AddCommGrpCat.{0} y).map (onInverse hc hd A D a).hom
      ((stalkUnit f (Parallel.sheaf c hc A) y).hom z)) =
      fiber hc hd A D a y (stalkValue hc A (f y) z) := by
  obtain ⟨U,hu,s,rfl⟩ := exists_germ_eq (Parallel.sheaf c hc A).obj z
  unfold onInverse
  rw [adjoint_germ f _ y (le_refl (pre f U)) hu s,stalkValue_germ,stalkValue_germ]
  have h : (show Parallel.sectionGroup d hd D (pre f U) from
      restrictSec f (underlying hc hd A D a) (le_refl (pre f U)) s) =
      component hc hd A D a U s :=
    Subtype.ext (Open.restriction_refl D (pre f U) (component hc hd A D a U s).val)
  exact (congrArg (value hd D (pre f U) y) h).trans (fiber_apply hc hd A D a (y := y) hu s).symm

theorem adjoint_bijective_iff (y : N) :
    Function.Bijective ((stalkFunctor AddCommGrpCat.{0} y).map (onInverse hc hd A D a).hom) ↔
      Function.Bijective (fiber hc hd A D a y) := by
  let u := (stalkUnit f (Parallel.sheaf c hc A) y).hom
  have h := (ConcreteCategory.isIso_iff_bijective u).mp inferInstance
  let T := (stalkFunctor AddCommGrpCat.{0} y).map (onInverse hc hd A D a).hom
  have e : (stalkValue hd D y) ∘ (T ∘ u) = (fiber hc hd A D a y) ∘ (stalkValue hc A (f y)) :=
    funext (adjoint_value hc hd A D a y)
  rw [← Function.Bijective.of_comp_iff T h,← Function.Bijective.of_comp_iff'
    (stalkValue hd D y).bijective (T ∘ u),e]
  exact Function.Bijective.of_comp_iff _ (stalkValue hc A (f y)).bijective

theorem adjoint_iso_iff :
    IsIso (onInverse hc hd A D a) ↔ ∀ y, Function.Bijective (fiber hc hd A D a y) := by
  constructor
  · intro h y
    apply (adjoint_bijective_iff hc hd A D a y).mp
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  · intro h
    have : ∀ y : N, IsIso ((stalkFunctor AddCommGrpCat.{0} y).map (onInverse hc hd A D a).hom) :=
      fun y ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ((adjoint_bijective_iff hc hd A D a y).mpr (h y))
    exact isIso_of_stalkFunctor_map_iso _

end ANNS.ChapterII.LocalDeRham.LinearPull
