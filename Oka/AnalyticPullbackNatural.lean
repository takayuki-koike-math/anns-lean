module

public import Oka.AnalyticPullbackChange
public import Oka.SquareFlatLiftNatural

/-! Flat base change as a natural isomorphism on proper-support coherent coefficients for the analytic pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian Cartan BaseSquare TraceChange
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {M : SheafOfModules.{0} A.R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
variable (hf : ProperSupport f M) (hm : Coherent A.R M)

/-- The two functors on the full subcategory of proper-support coherent modules. -/
def natural (l : ∀ z, FlatAt v z) (q : ℕ) :
    (supported A.R f).ι ⋙ imageThenPull u.ringMap v.ringMap q ≅
      (supported A.R f).ι ⋙ pullThenImage (topMap u v a c b).σ (vertical u v a c b).σ q :=
  isoOn (square u v a c b) a.scalars (constants u v a c) q (supported A.R f)
    (fun _ e => flat_change u v a c b e.1 e.2 l q)

theorem natural_hom (l : ∀ z, FlatAt v z) (q : ℕ) (N : (supported A.R f).FullSubcategory) :
    (natural u v a c b l q).hom.app N = change u v a c b q N.obj := rfl

theorem natural_inv (l : ∀ z, FlatAt v z) (q : ℕ)
    {N L : (supported A.R f).FullSubcategory} (e : N ⟶ L) :
    (pullThenImage (topMap u v a c b).σ (vertical u v a c b).σ q).map
        ((supported A.R f).ι.map e) ≫ (natural u v a c b l q).inv.app L =
      (natural u v a c b l q).inv.app N ≫
        (imageThenPull u.ringMap v.ringMap q).map ((supported A.R f).ι.map e) :=
  (natural u v a c b l q).inv.naturality e
end Oka.Grauert.AnalyticPullback
