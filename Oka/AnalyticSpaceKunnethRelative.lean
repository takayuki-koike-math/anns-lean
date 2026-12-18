module

public import Oka.AnalyticSpaceKunnethExterior
public import Oka.AnalyticSpacePointModules
public import Oka.AnalyticSpaceBaseFlatProducts

/-! Relative Künneth decomposition on a fibre product under a split first factor and the projection formula for the second. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting


namespace Kunneth
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (n : Coherent Z.R N)

def terms (f : X ⟶ Y) (k : Z ⟶ Y) (M : SheafOfModules.{0} X.R)
    (N : SheafOfModules.{0} Z.R) (p q : ℕ) : SheafOfModules.{0} Y.R :=
  Tensor.obj ((image f q).obj M) ((image k p).obj N)

include h m n in
def relative (s : HasLifts f M) (u : ∀ q, CommutesUniversally f M q)
    (e : ∀ p q, IsIso (Projection.arrow k ((image f q).obj M) N p)) (r : ℕ) :
    (image (g ≫ k) r).obj (exterior j g M N) ≅ diagonal (terms f k M N) r :=
  composition g k _ (lifts sq h m n s fun q => u (q+1)) r ≪≫
    diagonalIso (F := iterated g k (exterior j g M N)) (G := terms f k M N)
      (fun p q => (image k p).mapIso (crossIso sq h m n q (u q)).symm ≪≫
        (asIso (Projection.arrow k ((image f q).obj M) N p)).symm) r

include h m n in
def universal (s : HasLifts f M) (u : ∀ q, CommutesUniversally f M q)
    (l : ProperSupport k.base N) (v : ∀ p, CommutesUniversally k N p) (r : ℕ) :
    (image (g ≫ k) r).obj (exterior j g M N) ≅ diagonal (terms f k M N) r :=
  relative sq h m n s u (fun p q =>
    (Projection.universal_iso p l n).mp (v p) (on_support f h m q)) r
end Kunneth
end Oka.Grauert.AnalyticSpace
