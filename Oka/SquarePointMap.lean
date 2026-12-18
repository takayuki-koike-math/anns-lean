module

public import Oka.TraceTensorModule
public import Oka.SquareFibreTensor
public import Oka.BaseTensorQuotient

/-! The coefficient map on ambient stalks is semilinear over the arrow of base stalks. -/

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

theorem point_scalars (a : StalkRing.stalk S (k p)) :
    Ringed.scalar η z.val (alongHom u.σ (k p) (onFibre sq p z) a) =
      alongHom u'.σ p z (Ringed.scalar r.σ p a) := by
  obtain ⟨U,_,hu,b,rfl⟩ := StalkRing.repr a (show k p ∈ (⊤ : Opens Y) from trivial)
  rw [along_germ,Ringed.scalar_germ r.σ p,along_germ]
  have j : h z.val ∈ pre f U := contained (k p) f hu (sends sq p z.property)
  erw [Ringed.scalar_germ η z.val j (pull u.σ U b)]
  have e : z.val ∈ pre g (pre k U) := contained p g (show p ∈ pre k U from hu) z.property
  exact (StalkRing.restrict R' (inc sq U) e
    (pull η (pre f U) (pull u.σ U b))).symm.trans
      (congrArg (StalkRing.germ R' e) (sq.scalars U b))

def pointMap :
    pointModule u (k p) d (onFibre sq p z) M →ₛₗ[Ringed.scalar r.σ p] pointModule u' p d' z N where
  toFun := Ringed.stalkMap η d d' z.val v
  map_add' := map_add _
  map_smul' := by
    intro s y
    exact (Ringed.on_act η d d' z.val v (alongHom u.σ (k p) (onFibre sq p z) s) y).trans
      (congrArg (fun b => StalkModule.act b (Ringed.stalkMap η d d' z.val v y))
        (point_scalars u u' r sq p z s))

theorem point_formula (y : G d M (h z.val)) :
    pointMap u u' r sq v d d' p z y = Ringed.stalkMap η d d' z.val v y := rfl
end Oka.Grauert.BaseSquare
