module

public import Oka.TraceTensorStalk
public import Oka.TraceTowerModule

/-! A compatible description of the local ring action on the sheaf and on its cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : Ringed.Arrow R S f) (p : Y) {B : Functions Y} (D : Thickening S B)
variable (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (q : ℕ) (x : Fiber f p)

def alongHom : StalkRing.stalk S p →+* StalkRing.stalk R x.val := by
  rcases x with ⟨x,hx⟩
  change f x = p at hx
  subst p
  exact Ringed.scalar σ x

theorem along_germ (h : p ∈ U) (a : Coeff S U) :
    alongHom σ p x (StalkRing.germ S h a) =
      StalkRing.germ R (show x.val ∈ pre f U from contained p f h x.property) (pull σ U a) := by
  rcases x with ⟨x,hx⟩
  change f x = p at hx
  subst p
  exact Ringed.scalar_germ σ x h a

def atPoint :
    let _ := StalkRing.ring D p
    FibreTensor.Model (StalkRing.stalk S p) (AbPoint.functor x) (trace f p M) :=
  let _ := StalkRing.ring D p
  let _ := structureAt d M x.val
  let _ := Module.compHom (G d M x.val) (alongHom σ p x)
  ⟨ModuleCat.of (StalkRing.stalk S p) (G d M x.val),stalk (Fiber f p) d M x⟩

theorem point_action (r : StalkRing.stalk S p) (z : G d M x.val) :
    AbPoint.map x (TraceGerm.scalar σ p M r) (stalk (Fiber f p) d M x z) =
      stalk (Fiber f p) d M x (act (alongHom σ p x r) z) := by
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr r (show p ∈ (⊤ : Opens Y) from trivial)
  rw [along_germ,TraceGerm.scalar_germ]
  exact stalk_scalar _ d M x _ _ _

def action :
    let _ := StalkRing.ring D p
    FibreTensor.Action (StalkRing.stalk S p) (trace f p M) q := by
  let _ := StalkRing.ring D p
  exact {
    scalar := TraceGerm.scalar σ p M
    stalk := atPoint σ p D d M
    coh := ⟨TraceTower.H σ p M q,AddEquiv.refl _⟩
    at_point := fun y r z => point_action σ p d M y r z
    on_coh _ _ := rfl }
end Oka.Grauert.TraceTensor
