module

public import Oka.AnalyticSpaceImageUniversalEpi
public import Oka.AnalyticSpaceUnitEpi
public import Oka.AnalyticSpaceLinearDomain

/-! Universal epimorphy implies injectivity on sections over every open, without any properness requirement. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {f : X ⟶ Y} (a : UniversallyEpic f)

open LinearSpace

theorem open_injective (U : Opens Y) (l : Lands (OpenPart.inclusion U) U) :
    Function.Injective l.onBase := by
  intro s t e
  apply GermFamily.germ_ext
  intro x
  apply ((OpenPart.immersion U).stalk x).injective
  exact (l.onBase_germ s x).symm.trans
    ((congrArg (global _ x) e).trans (l.onBase_germ t x))

include a

theorem UniversallyEpic.sections (U : Opens Y) :
    Function.Injective (Transfer.pull f.lift.σ U) := by
  let i := OpenPart.inclusion U
  let j := pullback.fst f i
  let g := pullback.snd f i
  have w : j ≫ f = g ≫ i := pullback.condition
  have l : Lands i U := fun x => x.property
  have m : Lands (j ≫ f) U := by rw [w]; exact l.comp g
  have b (s : Coeff Y.R U) : Transfer.pull g.lift.σ ⊤ (l.onBase s) = m.onBase s :=
    (l.onBase_natural g s).symm.trans (Lands.onBase_eq w.symm _ _ _)
  have : Epi g := a _ i
  intro s t e
  apply open_injective U l
  apply ProperImage.global_injective g
  rw [b,b]
  exact congrArg (ρ _ m.full) (congrArg (Transfer.pull j.lift.σ (pre f.base U)) e)

theorem UniversallyEpic.mono : Mono (Evaluated.unitMap f.lift.σ) :=
  UnitMap.monic_of_sections f a.sections
end BaseChange
end Oka.Grauert.AnalyticSpace
