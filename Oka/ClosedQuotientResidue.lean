module

public import Oka.AnalyticRingStalk
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Values for local functions on an arbitrary subset, modulo prescribed ideals in the ambient stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}

abbrev Residue (y : Y) :=
  let _ := StalkRing.ring D y
  stalk S y ⧸ F y

scoped instance residueRing (y : Y) : CommRing (Residue D F y) :=
  let _ := StalkRing.ring D y
  inferInstanceAs (CommRing (stalk S y ⧸ F y))

abbrev mk (y : Y) : stalk S y →+* Residue D F y :=
  let _ := StalkRing.ring D y
  Ideal.Quotient.mk (F y)

theorem mk_surjective (y : Y) : Function.Surjective (mk D F y) := by
  let _ := StalkRing.ring D y
  exact Ideal.Quotient.mk_surjective

theorem mk_eq_zero (a : stalk S y) : mk D F y a = 0 ↔ a ∈ F y := by
  let _ := StalkRing.ring D y
  exact Ideal.Quotient.eq_zero_iff_mem

abbrev value (h : y ∈ U) : Coeff S U →+* Residue D F y :=
  (mk D F y).comp (germ S h)

theorem value_res (i : V ≤ U) (h : y ∈ V) (a : Coeff S U) :
    value D F h (ρ S i a) = value D F (i h) a :=
  congrArg (mk D F y) (StalkRing.restrict S i h a)

theorem value_zero (h : y ∈ U) (a : Coeff S U) :
    value D F h a = 0 ↔ germ S h a ∈ F y :=
  mk_eq_zero D F _

theorem value_iff (h : y ∈ U) (k : y ∈ V) (a : Coeff S U) (b : Coeff S V) :
    value D F h a = value D F k b ↔ germ S h a - germ S k b ∈ F y := by
  rw [← mk_eq_zero D,map_sub,sub_eq_zero]
  rfl
end Oka.Grauert.ClosedQuotient
