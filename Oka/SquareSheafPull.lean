module

public import Oka.SquareSheafCriteria

/-! Canonical base change for the pullback coefficient sheaf and factorization for any coefficient arrow. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {B : Functions Y} {B' : Functions Y'} (D : Thickening S B) (D' : Thickening S' B')
variable (q : ℕ)
open StalkRing TraceTower
open scoped TensorProduct

/-- Base change with the coefficient sheaf itself pulled back by the top arrow. -/
def pullChange (M : SheafOfModules.{0} R) :
    (Ringed.back κ).obj (im σ M q) ⟶ im τ ((Ringed.back η).obj M) q :=
  sheafChange sq (Ringed.unit η M) d d' q

@[reassoc]
theorem pullChange_natural (a : M ⟶ M₁) :
    (Ringed.back κ).map (((direct σ).rightDerived q).map a) ≫ pullChange sq d d' q M₁ =
      pullChange sq d d' q M ≫ ((direct τ).rightDerived q).map ((Ringed.back η).map a) :=
  sheafChange_natural sq _ d d' q a _ _ (Ringed.unit_natural η a).symm

theorem via_pull :
    sheafChange sq v d d' q =
      pullChange sq d d' q M ≫ ((direct τ).rightDerived q).map (Ringed.adjoint η v) := by
  have e := sheafChange_natural sq (Ringed.unit η M) d d' q (𝟙 M) (Ringed.adjoint η v) v
    ((Category.id_comp v).trans (Ringed.triangle η v).symm)
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp] at e
  exact e
end Oka.Grauert.BaseSquare
