module

public import Oka.AnalyticSpaceBaseFlat
public import Oka.SquareFlatLiftNatural

/-! Flat base change is a natural isomorphism on coherent coefficients proper on their support. -/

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

variable (l : ∀ z, FlatAt k z)

def iso (h : ProperSupport f.base M) (m : Coherent X.R M) (l : ∀ z, FlatAt k z) (q : ℕ) :
    (pull k).obj ((image f q).obj M) ≅ (image g q).obj ((pull j).obj M) :=
  let _ := flat_change sq h m l q
  asIso (change sq q M)

theorem iso_hom (h : ProperSupport f.base M) (m : Coherent X.R M) (q : ℕ) :
    (iso sq h m l q).hom = change sq q M := rfl

def flatNatural (l : ∀ z, FlatAt k z) (q : ℕ) :
    (supported X.R f.base).ι ⋙ imageThenPull f.lift.σ k.lift.σ q ≅
      (supported X.R f.base).ι ⋙ pullThenImage j.lift.σ g.lift.σ q :=
  isoOn (commutes sq.w) X.scalars W.scalars q (supported X.R f.base)
    (fun _ e => flat_change sq e.1 e.2 l q)

theorem flatNatural_hom (q : ℕ) (L : (supported X.R f.base).FullSubcategory) :
    (flatNatural sq l q).hom.app L = change sq q L.obj := rfl

theorem flatNatural_inv (q : ℕ) {L K : (supported X.R f.base).FullSubcategory} (a : L ⟶ K) :
    (pullThenImage j.lift.σ g.lift.σ q).map ((supported X.R f.base).ι.map a) ≫
        (flatNatural sq l q).inv.app K =
      (flatNatural sq l q).inv.app L ≫
        (imageThenPull f.lift.σ k.lift.σ q).map ((supported X.R f.base).ι.map a) :=
  (flatNatural sq l q).inv.naturality a
end BaseChange
end Oka.Grauert.AnalyticSpace
