module

public import Oka.SquareFlatRings

/-! The infinitesimal ring test applies to any coefficient whose linearized stalk map is invertible. -/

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
open TraceTensor StalkRing
open scoped TensorProduct

theorem moduleTest (E : ModuleCat.{0} (stalk S' p)) (a : RingTest u u' r sq p z E)
    (b : Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    let _ := ring D (k p)
    let _ := ring D' p
    Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z) E) := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  let _ := structureAt d M (h z.val)
  let _ := structureAt d' N z.val
  let _ := Module.compHom (G d M (h z.val)) (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z))
  let _ := Module.compHom (G d' N z.val) (alongHom u'.σ p z)
  let _ := IsScalarTower.of_compHom (stalk S (k p)) (stalk R (h z.val)) (G d M (h z.val))
  let _ := IsScalarTower.of_compHom (stalk S' p) (stalk R' z.val) (G d' N z.val)
  exact BaseTensor.on_modules (Ringed.scalar η z.val) (ringArrow u u' r sq p z) (fun _ => rfl)
    (M := G d M (h z.val)) (N := G d' N z.val) (E := E)
    (Ringed.stalkMap η d d' z.val v) (pointMap u u' r sq v d d' p z)
    (fun _ => rfl) b a
end Oka.Grauert.BaseSquare
