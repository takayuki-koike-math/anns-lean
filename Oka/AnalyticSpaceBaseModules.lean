module

public import Oka.AnalyticSpaceBaseArtin
public import Oka.AnalyticSpaceGrauert
public import Oka.SquareSupportJets

/-! Pullback, proper support and flatness for full analytic cartesian squares. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M N : SheafOfModules.{0} X.R}

abbrev pull (f : X ⟶ Y) : SheafOfModules.{0} Y.R ⥤ SheafOfModules.{0} X.R :=
  Ringed.back f.lift.σ

abbrev change (q : ℕ) (M : SheafOfModules.{0} X.R) :
    (pull k).obj ((image f q).obj M) ⟶ (image g q).obj ((pull j).obj M) :=
  pullChange (commutes sq.w) X.scalars W.scalars q M

theorem natural (q : ℕ) (a : M ⟶ N) :
    (pull k).map ((image f q).map a) ≫ change sq q N =
      change sq q M ≫ (image g q).map ((pull j).map a) :=
  pullChange_natural (commutes sq.w) X.scalars W.scalars q a

theorem coherent_pull (j : W ⟶ X) (m : Coherent X.R M) :
    Coherent W.R ((pull j).obj M) :=
  Ringed.back_coherent j.lift.σ X.scalars W.scalars W.T X.T m W.coherent

include sq

theorem proper_module (h : ProperSupport f.base M) : ProperSupport g.base ((pull j).obj M) :=
  cartesian_back (commutes sq.w) X.scalars W.scalars X.T W.T (cartesian sq) h

theorem coherent_image (h : ProperSupport f.base M) (m : Coherent X.R M) (q : ℕ) :
    Coherent Z.R ((image g q).obj ((pull j).obj M)) :=
  on_support g (proper_module sq h) (coherent_pull j m) q

theorem flat_module (m : Coherent X.R M) (z : Z) (l : FlatAlong f.lift M (k.base z) X.scalars) :
    FlatAlong g.lift ((pull j).obj M) z W.scalars :=
  flat_of_tests f.lift g.lift k.lift (commutes sq.w) (Ringed.unit j.lift.σ M)
    X.scalars W.scalars z W.atlas Z.atlas
    (Ringed.back_finite j.lift.σ X.scalars W.scalars W.T X.T m.1) l (jets sq z).jets
    (fun w => Ringed.unit_tensor j.lift.σ X.scalars W.scalars w.val M W.T X.T)
end BaseChange
end Oka.Grauert.AnalyticSpace
