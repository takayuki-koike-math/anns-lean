module

public import Oka.TraceTensorSource

/-! The module at a fibre point over the base local ring, with projection and action formulas. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} {v : M ⟶ N}
variable (x : Fiber f p)

def pointModule (M : SheafOfModules.{0} R) : ModuleCat.{0} (StalkRing.stalk S p) :=
  let _ := structureAt d M x.val
  let _ := Module.compHom (G d M x.val) (alongHom u.σ p x)
  ModuleCat.of (StalkRing.stalk S p) (G d M x.val)

def project (v : M ⟶ N) : pointModule u p d x M →+ pointModule u p d x N :=
  (morph d x.val v).toAddMonoidHom

theorem project_onto (v : M ⟶ N) [Epi v] : Function.Surjective (project u p d x v) :=
  ComplexStalk.onto d x.val v

theorem project_kernel (t : Presents d (IdealFamily.pulled u P) v) (w : pointModule u p d x M) :
    project u p d x v w = 0 ↔
      w ∈ P p • (⊤ : Submodule (StalkRing.stalk S p) (pointModule u p d x M)) :=
  (t.2 x.val w).trans (member u p d x P w)

theorem point_scalar (r : StalkRing.stalk S p) (w : pointModule u p d x M) :
    AbPoint.map x (TraceGerm.scalar u.σ p M r) (stalk (Fiber f p) d M x w) =
      stalk (Fiber f p) d M x (r • w) :=
  point_action u.σ p d M x r w

theorem project_move (v : M ⟶ N) (w : pointModule u p d x M) :
    AbPoint.map x (traceMap f p v) (stalk (Fiber f p) d M x w) =
      stalk (Fiber f p) d N x (project u p d x v w) :=
  stalk_natural _ d x v w
end Oka.Grauert.TraceTensor
