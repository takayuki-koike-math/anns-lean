module

public import Oka.FlatLiftLocal
public import Oka.SquareFreeFlat
public import Oka.AnalyticJetLength

/-! Continuous factorizations on analytic base stalks under flatness, with no finiteness assumption on the new stalk. -/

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

variable (b : Atlas B) (b' : Atlas B')

/-- Flatness of the map of base stalks, with no finiteness assumption. -/
def BaseFlat : Prop :=
  let _ := ring D (k p)
  Module.Flat (stalk S (k p)) (baseModule r p)

def AdicFactors : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  FlatLift.Factors (Ringed.scalar r.σ p) (maximal D (k p)) (maximal D' p)

include c b b' in
theorem adic_factors (hc : (D.map ⊤).comp c = b.scalars) (l : BaseFlat r p) :
    AdicFactors r p := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := StalkRing.isLocal D b (k p)
  let _ := StalkRing.isLocal D' b' p
  let _ := StalkRing.noetherian D' b' p
  let _ := (StalkModule.constants c (k p)).toAlgebra
  have i := maps_maximal r p
  have j := residue_onto r p b
  change FlatLift.Factors (Ringed.scalar r.σ p) (maximal D (k p)) (maximal D' p)
  rw [maximal_eq D b (k p),maximal_eq D' b' p] at i ⊢
  rw [maximal_eq D' b' p] at j
  refine FlatLift.adic_factors ℂ (Ringed.scalar r.σ p) i j ?_ l
  intro n
  rw [← maximal_eq D b (k p)]
  exact LocalRank.ring_finite D c (k p) b hc n
end Oka.Grauert.BaseSquare
