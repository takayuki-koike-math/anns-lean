module

public import Oka.SquarePointRealize
public import Oka.TraceTensorFinite

/-! Cohomology comparison with a variable scalar on the infinitesimal neighbourhood. -/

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
variable (b : Atlas B) (b' : Atlas B')
variable (k' : FlatAlong u' N p d')
open TraceTensor TraceFormal
open scoped TensorProduct

def jetTrace (N : SheafOfModules.{0} R') (n : ℕ) : AbSheaf (Fiber g p) :=
  trace g p (piece u' d' (pointIdeal D' p) N n)

def jetArrow (n : ℕ) (t : StalkRing.stalk S' p) :
    trace f (k p) M ⟶ (directAb (onFibre sq p)).obj (jetTrace u' d' p N n) :=
  coefficients sq v p ≫ (directAb (onFibre sq p)).map
    (TraceGerm.scalar u'.σ p N t ≫ traceMap g p (π u' d' (pointIdeal D' p) N n))

def jetCoefficient (n : ℕ) (y : jetOver r p n) :
    trace f (k p) M ⟶ (directAb (onFibre sq p)).obj (jetTrace u' d' p N n) :=
  jetArrow u u' r sq v d' p n (jetLift r p n y)

variable (t : Topology.IsInducing (onFibre sq p))
include t in
theorem jetPoint (n : ℕ) (a : StalkRing.stalk S' p)
    (w : pointModule u (k p) d (onFibre sq p z) M) :
    TraceOver.directEquiv (onFibre sq p) t z (jetTrace u' d' p N n)
      (AbPoint.map (onFibre sq p z) (jetArrow u u' r sq v d' p n a)
        (TraceTensor.stalk (Fiber f (k p)) d M (onFibre sq p z) w)) =
      TraceTensor.stalk (Fiber g p) d' (piece u' d' (pointIdeal D' p) N n) z
        (TraceTensor.project u' p d' z (π u' d' (pointIdeal D' p) N n)
          (a • pointMap u u' r sq v d d' p z w)) := by
  unfold jetArrow jetTrace
  rw [AbPoint.comp,TraceOver.direct_natural,coefficients_apply u u' r sq v d d' p z t w,
    AbPoint.comp,point_scalar u' p d' z,project_move u' p d' z]
end Oka.Grauert.BaseSquare
