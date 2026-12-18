module

public import Oka.RingedBackExt
public import Oka.SquareTensorDefinition

/-! Base change as a morphism of sheaves of modules, including its comparison with the pointwise construction. -/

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

/-- The actual morphism from pullback of the derived image to the new derived image. -/
def sheafChange : (Ringed.back κ).obj (im σ M q) ⟶ im τ N q :=
  Ringed.adjoint κ (derived sq v d d' q)

@[reassoc]
theorem sheafChange_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    (Ringed.back κ).map (((direct σ).rightDerived q).map a) ≫ sheafChange sq w d d' q =
      sheafChange sq v d d' q ≫ ((direct τ).rightDerived q).map b :=
  Ringed.adjoint_natural κ _ _ _ _ (derived_natural sq v d d' q a b w e)

theorem sheafChange_stalk :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' ((Ringed.back κ).obj (im σ M q)) p
    ∀ z : stalk S' p ⊗[stalk S (k p)] source σ c (k p) M q,
      morph c' p (sheafChange sq v d d' q)
          (Ringed.stalkEquiv κ c c' p (im σ M q) D' D z) =
        baseChange sq v d d' c c' p D D' q z :=
  Ringed.adjoint_stalk κ c c' p (derived sq v d d' q) D' D
end Oka.Grauert.BaseSquare
