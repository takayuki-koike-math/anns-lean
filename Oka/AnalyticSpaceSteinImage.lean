module

public import Oka.AnalyticSpaceImageEpi
public import Oka.AnalyticSpaceValues

/-! The core of a proper analytic image is injective on pullbacks of sections, and has exactly the fibres of the given map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinModel
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}
variable {I : Type} [Fintype I]

theorem injective (f : X ⟶ Y) (h : IsProperMap f.base) (U : Opens (ProperImage.space f h)) :
    Function.Injective (pull (ProperImage.core f h).lift.σ U) := by
  intro s t e
  apply GermFamily.germ_ext
  rintro ⟨z,hz⟩
  apply ProperImage.jointly_injective f h
  intro x hx
  change (ProperImage.core f h).base x = z at hx
  subst z
  exact (pullAt_germ (ProperImage.core f h).lift x hz s).trans
    ((congrArg (germ X.R (U := pre (ProperImage.core f h).base U) hz) e).trans
      (pullAt_germ (ProperImage.core f h).lift x hz t).symm)

theorem fibre (f : X ⟶ Y) (h : IsProperMap f.base) (x y : X) :
    (ProperImage.core f h).base x = (ProperImage.core f h).base y ↔ f.base x = f.base y := by
  have t (z : X) : (ProperImage.inclusion f h).base ((ProperImage.core f h).base z) =
      f.base z := base_apply (ProperImage.factorization f h) z
  exact ⟨fun d => (t x).symm.trans ((congrArg (ProperImage.inclusion f h).base d).trans (t y)),
    fun e => (ProperImage.ideal f h).immersion.closed.injective
      ((t x).trans (e.trans (t y).symm))⟩

theorem generators (f : X ⟶ Y) (h : IsProperMap f.base) (y : Y) :
    ∃ (V : Opens Y) (_ : y ∈ V) (I : Type) (_ : Fintype I)
      (s : I → Coeff X.R (pre f.base V)), Evaluated.Expansion f.lift.σ V s :=
  Evaluated.of_finite f.lift.σ (ProperImage.coherent f h).1 y
end SteinModel
end Oka.Grauert.AnalyticSpace
