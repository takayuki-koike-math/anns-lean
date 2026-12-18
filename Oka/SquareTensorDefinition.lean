module

public import Oka.SquareExactSemilinear
public import Oka.ChangeScalarsTransport

/-! The tensor base-change arrow on the actual stalks of higher direct images. -/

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

def baseChange :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    stalk S' p ⊗[stalk S (k p)] source σ c (k p) M q →ₗ[stalk S' p] source τ c' p N q := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact ChangeScalars.extend (onStalk sq v d d' c c' p q)

theorem baseChange_tmul (s : stalk S' p) (x : source σ c (k p) M q) :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    let _ := structureAt c (im σ M q) (k p)
    let _ := structureAt c' (im τ N q) p
    baseChange sq v d d' c c' p D D' q (s ⊗ₜ[stalk S (k p)] x) =
      s • onStalk sq v d d' c c' p q x := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := structureAt c (im σ M q) (k p)
  let _ := structureAt c' (im τ N q) p
  exact ChangeScalars.on_tmul (onStalk sq v d d' c c' p q) s x

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

def tensorFibre :
    let _ := ring D (k p)
    let _ := ring D' p
    let _ := (Ringed.scalar κ p).toAlgebra
    stalk S' p ⊗[stalk S (k p)] H σ (k p) M q →ₗ[stalk S' p] H τ p N q := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact ChangeScalars.extend (semilinear sq v d d' c c' p hf hg q)
end Oka.Grauert.BaseSquare
