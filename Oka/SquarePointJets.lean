module

public import Oka.SquarePointResidue

/-! Jets on the new base viewed as finite-length coefficients on the old base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing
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
variable (b : Atlas B) (b' : Atlas B')
variable (k' : FlatAlong u' N p d')
open TraceTensor TraceFormal
open scoped TensorProduct

def jetModule (D' : Thickening S' B') (p : Y') (n : ℕ) :
    ModuleCat.{0} (StalkRing.stalk S' p) :=
  let _ := ring D' p
  ModuleCat.of _ (StalkRing.stalk S' p ⧸ maximal D' p ^ n)

def jetOver (n : ℕ) : ModuleCat.{0} (StalkRing.stalk S (k p)) :=
  let _ := ring D (k p)
  let _ := ring D' p
  BaseTensor.res (Ringed.scalar r.σ p) (jetModule D' p n)

def jetMk (n : ℕ) : StalkRing.stalk S' p →+ jetOver r p n :=
  let _ := ring D' p
  (Ideal.Quotient.mk (maximal D' p ^ n)).toAddMonoidHom

theorem jetMk_onto (n : ℕ) : Function.Surjective (jetMk r p n) := by
  let _ := ring D' p
  exact Ideal.Quotient.mk_surjective

def jetLift (n : ℕ) (y : jetOver r p n) : StalkRing.stalk S' p :=
  (jetMk_onto r p n y).choose

theorem jetLift_spec (n : ℕ) (y : jetOver r p n) :
    jetMk r p n (jetLift r p n y) = y :=
  (jetMk_onto r p n y).choose_spec

include b' in
theorem jet_length (n : ℕ) :
    IsFiniteLength (StalkRing.stalk S' p) (jetModule D' p n) := by
  let _ := ring D' p
  let _ := StalkRing.isLocal D' b' p
  let _ := StalkRing.noetherian D' b' p
  exact Flatness.quotient_length (maximal D' p ^ n) (n := n)
    (by rw [StalkRing.maximal_eq D' b' p])

include b b' in
theorem jetOver_length (n : ℕ) :
    IsFiniteLength (StalkRing.stalk S (k p)) (jetOver r p n) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := StalkRing.isLocal D b (k p)
  let _ := StalkRing.isLocal D' b' p
  have l := maps_maximal r p
  have s := residue_onto r p b
  rw [StalkRing.maximal_eq D b (k p),StalkRing.maximal_eq D' b' p] at l
  rw [StalkRing.maximal_eq D' b' p] at s
  exact BaseTensor.finite _ l s (jet_length p b' n)
end Oka.Grauert.BaseSquare
