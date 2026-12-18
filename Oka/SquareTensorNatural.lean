module

public import Oka.SquareTensorCriteria
public import Oka.FormalComparisonStalk

/-! Functoriality on higher direct images after tensoring the source stalk with the new base ring. -/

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

theorem baseChange_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    let _ := structureAt c (im σ M₁ q) (k p)
    let _ := structureAt c' (im τ N₁ q) p
    ∀ z : stalk S' p ⊗[stalk S (k p)] source σ c (k p) M q,
      baseChange sq w d d' c c' p D D' q
          ((FormalComparison.linear c (k p) (((direct σ).rightDerived q).map a)).baseChange (stalk S' p) z) =
        FormalComparison.linear c' p (((direct τ).rightDerived q).map b)
          (baseChange sq v d d' c c' p D D' q z) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := (Ringed.scalar κ p).toAlgebra
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  let _ := structureAt c (im σ M₁ q) (k p)
  let _ := structureAt c' (im τ N₁ q) p
  dsimp only
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul,baseChange_tmul,baseChange_tmul,map_smul]
    exact congrArg (fun y : source τ c' p N₁ q => s • y)
      (stalk_natural sq v d d' c c' p q a b w e x)
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]
end Oka.Grauert.BaseSquare
