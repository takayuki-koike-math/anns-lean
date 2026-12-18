module

public import Oka.SquareSheafPull

/-! Natural comparison in the coefficient sheaf and restriction to any full subcategory. -/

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
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable (q : ℕ)

abbrev imageThenPull (σ : Ringed.Arrow R S f) (κ : Ringed.Arrow S' S k) (q : ℕ) :=
  (direct σ).rightDerived q ⋙ Ringed.back κ

abbrev pullThenImage (η : Ringed.Arrow R' R h) (τ : Ringed.Arrow R' S' g) (q : ℕ) :=
  Ringed.back η ⋙ (direct τ).rightDerived q

def comparisonNat : imageThenPull σ κ q ⟶ pullThenImage η τ q where
  app M := pullChange sq d d' q M
  naturality _ _ a := pullChange_natural sq d d' q a

variable (P : ObjectProperty (SheafOfModules.{0} R))
variable (e : ∀ M, P M → IsIso (pullChange sq d d' q M))

def isoOn : P.ι ⋙ imageThenPull σ κ q ≅ P.ι ⋙ pullThenImage η τ q :=
  NatIso.ofComponents
    (fun M => let _ := e M.obj M.property; asIso (pullChange sq d d' q M.obj))
    (fun a => pullChange_natural sq d d' q (P.ι.map a))

theorem isoOn_hom :
    (isoOn sq d d' q P e).hom = Functor.whiskerLeft P.ι (comparisonNat sq d d' q) := rfl
end Oka.Grauert.BaseSquare
