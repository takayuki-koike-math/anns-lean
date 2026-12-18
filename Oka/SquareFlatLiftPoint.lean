module

public import Oka.SquareFlatLiftBase
public import Oka.TraceLiftFamily
public import Oka.SquareJetFormula
public import Oka.SquareFlatModule

/-! The actual coefficient tensor isomorphism at each order suffices to recognize the new fibre sheaf without flatness of either family. -/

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

/-- The coefficient square at all infinitesimal orders. -/
def TensorJets : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  ∀ z : Fiber g p, ∀ n, Function.Bijective (BaseTensor.compare
    (pointMap u u' r sq v d d' p z) (jetModule D' p n))

theorem tensor_jets (l : ∀ z, JetTest u u' r sq p z)
    (e : ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    TensorJets u u' r sq v d d' p :=
  fun z n => moduleTest u u' r sq v d d' p z _ (l z n) (e z)

variable [T2Space Y'] (b' : Atlas B') (l : TensorJets u u' r sq v d d' p)
open TraceFormal

include b' l in
theorem jet_point (n : ℕ) :
    let _ := ring D (k p)
    ∃ e : (jetOver r p n ⊗[stalk S (k p)]
        pointModule u (k p) d (onFibre sq p z) M) ≃+
          pointModule u' p d' z (piece u' d' (pointIdeal D' p) N n), ∀ a w,
      e (jetMk r p n a ⊗ₜ[stalk S (k p)] w) =
        TraceTensor.project u' p d' z (π u' d' (pointIdeal D' p) N n)
          (a • pointMap u u' r sq v d d' p z w) := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact BaseTensor.realize (pointMap u u' r sq v d d' p z) (maximal D' p ^ n)
    (TraceTensor.project u' p d' z (π u' d' (pointIdeal D' p) N n))
    (project_onto u' p d' z _)
    (power_kernel u' p d' z b' N n)
    (l z n)
end Oka.Grauert.BaseSquare
