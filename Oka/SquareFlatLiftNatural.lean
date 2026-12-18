module

public import Oka.SquareNaturalComparison
public import Oka.SquareFlatLiftMixed

/-! The flat base change isomorphism, natural on the full subcategory of coherent coefficients proper on their support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing ClosedSupport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {A : Functions X} {A' : Functions X'} {B : Functions Y} {B' : Functions Y'}
variable {T : Thickening R A} {D : Thickening S B} {T' : Thickening R' A'} {D' : Thickening S' B'}
variable {F : Grauert.Map A B f} {F' : Grauert.Map A' B' g}
variable (u : Layers.Lift T D F) (u' : Layers.Lift T' D' F')
variable {η : Ringed.Arrow R' R h}
variable {K : Grauert.Map B' B k} (r : Layers.Lift D' D K)
variable (sq : BaseSquare.Commutes u.σ u'.σ η r.σ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {P P₁ : Ideals S} {Q Q₁ : Ideals S'}
variable (z : Fiber g p)
open TraceTensor StalkRing
open scoped TensorProduct
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X']
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space Y'] [LocallyCompactSpace Y'] [SecondCountableTopology Y']
variable (a : Atlas A) (b : Atlas B) (a' : Atlas A') (b' : Atlas B')
variable (hf : ProperSupport f M) (hg : ProperSupport g N)
variable (hM : Coherent R M) (hN : Coherent R' N)
variable (t : Cartesian sq) (j : ∀ p z, JetTest u u' r sq p z)
variable (hrx : Coherent R' (SheafOfModules.unit R'))
variable (w : ∀ p : Y', AdicFactors r p)
variable (l : ∀ p, BaseFlat r p)

/-- Coherent sheaves proper on their closed support over the given base. -/
def supported (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (f : TopCat.of X ⟶ TopCat.of Y) :
    ObjectProperty (SheafOfModules.{0} R) :=
  fun M => ProperSupport f M ∧ Coherent R M

/-- Flat base change as a natural isomorphism on the full subcategory of coherent
sheaves proper on their support. -/
def flatNatural (q : ℕ) :
    (supported R f).ι ⋙ imageThenPull u.σ r.σ q ≅
      (supported R f).ι ⋙ pullThenImage η u'.σ q :=
  isoOn sq d d' q (supported R f) (fun _ e =>
    flat_pull u u' r sq d d' c c' a b a' b' e.1 e.2 t j hrx l q)

theorem flatNatural_hom (q : ℕ) (M : (supported R f).FullSubcategory) :
    (flatNatural u u' r sq d d' c c' a b a' b' t j hrx l q).hom.app M =
      pullChange sq d d' q M.obj := rfl

theorem flatNatural_inv (q : ℕ) {M N : (supported R f).FullSubcategory} (e : M ⟶ N) :
    (pullThenImage η u'.σ q).map ((supported R f).ι.map e) ≫
      (flatNatural u u' r sq d d' c c' a b a' b' t j hrx l q).inv.app N =
    (flatNatural u u' r sq d d' c c' a b a' b' t j hrx l q).inv.app M ≫
      (imageThenPull u.σ r.σ q).map ((supported R f).ι.map e) :=
  (flatNatural u u' r sq d d' c c' a b a' b' t j hrx l q).inv.naturality e
end Oka.Grauert.BaseSquare
