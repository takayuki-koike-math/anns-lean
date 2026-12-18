module

public import Oka.QuotientSpaceIdeals

/-! Induced morphisms between nonreduced closed analytic subspaces and their formulas on sections and stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {T : Thickening R A} {D : Thickening S B} {H : Thickening L C}
variable {f : TopCat.of X ⟶ TopCat.of Y} {j : TopCat.of Y ⟶ TopCat.of Z}
variable {g : Grauert.Map A B f} {i : Grauert.Map B C j}
variable (u : Layers.Lift T D g) (v : Layers.Lift D H i)
variable (F : IdealFamily.Ideals S) (G : IdealFamily.Ideals R)
variable (a : Atlas A) (b : Atlas B) (h : IdealFamily.Local F) (k : IdealFamily.Local G)

variable (l : IdealFamily.pulled u F ≤ G)

def arrow : TopCat.of (zeros G) ⟶ TopCat.of (zeros F) :=
  ClosedQuotient.into (Restriction.inclusion (zeros G) ≫ f) (lands u F G l)

theorem arrow_apply (x : zeros G) : (arrow u F G l x).val = f x.val := rfl

def reduced :
    Grauert.Map (A.induced (zeros G)) (B.induced (zeros F)) (arrow u F G l) :=
  ClosedQuotient.intoMap (lands u F G l)
    ((Restriction.holomorphic A (zeros G)).comp g)

def induced : Layers.Lift (ClosedQuotient.thick T G a k) (ClosedQuotient.thick D F b h)
    (reduced u F G l) :=
  ClosedQuotient.descend D F (restrictSource u G a k) b h (lands u F G l)
    ((descent_iff u F G a k).mpr l)

theorem induced_section (U : Opens Y) (s : Coeff S U) :
    pull (induced u F G a b h k l).σ (Restriction.cut (zeros F) U)
      (ClosedQuotient.project D F (zeros F) U s) =
    ClosedQuotient.project T G (zeros G) (pre f U) (pull u.σ U s) :=
  ClosedQuotient.descend_project D F (restrictSource u G a k) b h (lands u F G l)
    ((descent_iff u F G a k).mpr l) U s

theorem induced_stalk (x : zeros G) (s : stalk S (f x.val)) :
    pullAt (induced u F G a b h k l) x
      (pullAt (ClosedQuotient.inclusionLift D F b h) (arrow u F G l x) s) =
    pullAt (ClosedQuotient.inclusionLift T G a k) x (pullAt u x.val s) :=
  (ClosedQuotient.descend_germ D F (restrictSource u G a k) b h (lands u F G l)
    ((descent_iff u F G a k).mpr l) x s).trans
    ((ClosedQuotient.inclusionLift T G a k).comp_stalk u x s)

theorem induced_unique (w : ∀ x : zeros G, f x.val ∈ zeros F) :
    (∃! t : Layers.Lift (ClosedQuotient.thick T G a k) (ClosedQuotient.thick D F b h)
        (ClosedQuotient.intoMap (f := Restriction.inclusion (zeros G) ≫ f) w
          ((Restriction.holomorphic A (zeros G)).comp g)),
      ClosedQuotient.Factors D F w (restrictSource u G a k).σ t.σ) ↔ IdealFamily.pulled u F ≤ G :=
  (ClosedQuotient.lift_iff D F (restrictSource u G a k) b h w).trans (descent_iff u F G a k)
end Oka.Grauert.QuotientSpace
