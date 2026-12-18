module

public import Oka.TopDegreeCompactFormula
public import Oka.AnalyticDimensionInjection
public import Oka.AnalyticSpaceSupportPull
public import Oka.AnalyticSpaceBaseArtin

/-! Bounds on the dimension of fibres intersected with the module support persist under every analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open BaseChange AnalyticDimension

def Bound (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) : Prop :=
  ∀ y : Y, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q

theorem Bound.upper (b : Bound f M q) (h : ProperSupport f.base M) (m : Coherent X.R M) :
    Upper f M q := TopDegree.upper h m b

theorem on_pullback (sq : IsPullback j g f k) (m : Coherent X.R M) (z : Z)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q) :
    Bounded W.A (moduleSupport ((pull j).obj M) ∩ Fiber g.base z) q := by
  refine injective_bound W.atlas X.atlas j.hol
    (analytic_fibre_support g.hol W.T W.atlas Z.atlas (coherent_pull j m) z)
    (analytic_fibre_support f.hol X.T X.atlas Y.atlas m (k.base z)) ?_ ?_ b
  · rw [support_pull j m.1]
    intro w hw
    exact ⟨hw.1,(BaseSquare.onFibre (commutes sq.w) z ⟨w,hw.2⟩).property⟩
  · intro w hw u hu e
    have eq := (BaseChange.bijective sq z).1 (a₁ := ⟨w,hw.2⟩) (a₂ := ⟨u,hu.2⟩) (Subtype.ext e)
    exact congrArg Subtype.val eq

theorem Bound.pull (b : Bound f M q) (m : Coherent X.R M) (sq : IsPullback j g f k) :
    Bound g ((BaseChange.pull j).obj M) q :=
  fun z => on_pullback sq m z (b _)
end Oka.Grauert.AnalyticSpace.TopDegree
