module

public import Oka.NormalizeNormalDomain
public import Oka.NormalizeRingProductScalar

/-! Decompose the integral closure into the rings of the individual branches as algebras over the base stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

abbrev Points (A : Functions X) (p : X) := ↥(Fiber (projection A) p)

abbrev branchRing (w : Points A p) := baseStalk (functions A) w.val

/-- The local map to an individual branch. -/
abbrev branchMap (w : Points A p) : baseStalk A p →+* branchRing w :=
  TraceTensor.alongHom (projectionMap A).ringMap p w

scoped instance branchAlgebra (w : Points A p) : Algebra (baseStalk A p) (branchRing w) :=
  (branchMap w).toAlgebra

variable [T2Space X]

def fibreProduct (a : Atlas A) (p : X) :
    imageStalk A p ≃ₐ[baseStalk A p] (∀ w : Points A p, branchRing w) :=
  AlgEquiv.ofRingEquiv
    (f := directProduct (finite_over a) (functions A).R p) fun r =>
      funext fun w => directProduct_scalar (projectionMap A).ringMap p w (finite_over a) r

theorem fibreProduct_scalar (a : Atlas A) (r : baseStalk A p) (w : Points A p) :
    fibreProduct a p (scalarAt A p r) w = branchMap w r :=
  congrFun ((fibreProduct a p).commutes r) w

theorem fibreProduct_germ (a : Atlas A) (h : p ∈ U) (s : Coeff (imageRing A) U) (w : Points A p) :
    fibreProduct a p (germ (imageRing A) h s) w =
      germ (functions A).R (Fibres.atFibre h w).property s :=
  directProduct_germ (finite_over a) h s w

/-- The integral closure of the base stalk splits canonically into the local
rings of the branches over the point. -/
def closureProduct (a : Atlas A) (p : X) :
    Closure (baseStalk A p) ≃ₐ[baseStalk A p] (∀ w : Points A p, branchRing w) :=
  (integralEquiv a p).symm.trans (fibreProduct a p)
end Oka.Grauert.Normalize
