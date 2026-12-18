module

public import Oka.SquareArtinTests
public import Oka.SquareJetArrow
public import Oka.FibreTensorFree

/-! Pointwise comparison for the whole base stalk, before taking any quotient. -/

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

/-- The whole new base stalk as a module over the old one. -/
def baseModule : ModuleCat.{0} (stalk S (k p)) :=
  let _ := ring D (k p)
  let _ := ring D' p
  BaseTensor.res (Ringed.scalar r.σ p) (stalk S' p)

def FiniteFreeAt : Prop :=
  Module.Finite (stalk S (k p)) (baseModule r p) ∧
  Module.Free (stalk S (k p)) (baseModule r p)

/-- The actual extension-of-scalars condition at a fibre point. -/
def PointExtension : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z) (stalk S' p))

theorem extension_of_pushout (a : RingPushout u u' r sq p z)
    (b : Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    PointExtension u u' r sq v d d' p z := by
  let _ := ring D (k p)
  let _ := ring D' p
  exact moduleTest u u' r sq v d d' p z (ModuleCat.of (stalk S' p) (stalk S' p))
    (ring_test_of_pushout u u' r sq p z a _) b

theorem point_extension (b : PointExtension u u' r sq v d d' p z) :
    let _ := ring D (k p)
    ∃ e : (baseModule r p ⊗[stalk S (k p)]
        pointModule u (k p) d (onFibre sq p z) M) ≃+ pointModule u' p d' z N,
      ∀ (a : stalk S' p) w, e ((show baseModule r p from a) ⊗ₜ[stalk S (k p)] w) =
        a • pointMap u u' r sq v d d' p z w := by
  let _ := ring D (k p)
  let _ := ring D' p
  let e := AddEquiv.ofBijective (BaseTensor.compare (pointMap u u' r sq v d d' p z)
    (stalk S' p)) b
  exact ⟨e.trans (TensorProduct.lid (stalk S' p) (pointModule u' p d' z N)).toAddEquiv,
    fun _ _ => rfl⟩
end Oka.Grauert.BaseSquare
