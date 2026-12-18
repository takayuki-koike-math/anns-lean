module

public import Oka.SquarePointMap
public import Oka.TraceOverPointIso

/-! Transport of the coefficient square to the geometric stalks and compatibility with quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence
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

open TraceTensor
variable (t : Topology.IsInducing (onFibre sq p))

theorem coefficients_apply (w : pointModule u (k p) d (onFibre sq p z) M) :
    TraceOver.directEquiv (onFibre sq p) t z (trace g p N)
        (AbPoint.map (onFibre sq p z) (coefficients sq v p)
          (stalk (Fiber f (k p)) d M (onFibre sq p z) w)) =
      stalk (Fiber g p) d' N z (pointMap u u' r sq v d d' p z w) := by
  rw [TraceOver.at_point,stalk_apply,stalk_apply]
  refine (TraceOver.move_germ h (TraceOver.forget η v) (sends sq p) z
    (TraceOver.forgetStalk d M (h z.val) w)).trans ?_
  exact congrArg (CompactTrace.onStalk (Fiber g p) (under N) z).hom
    (TraceOver.forget_naturality η d d' z.val v w)

theorem point_natural (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) (y : pointModule u (k p) d (onFibre sq p z) M) :
    pointMap u u' r sq w d d' p z (TraceTensor.project u (k p) d (onFibre sq p z) a y) =
      TraceTensor.project u' p d' z b (pointMap u u' r sq v d d' p z y) :=
  Ringed.natural η d d' z.val v a b w e y
end Oka.Grauert.BaseSquare
