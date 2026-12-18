module

public import Oka.RestrictionValues

/-! A scalar on the subspace acts by its germ in the quotient ring. Ambient lifts compute the action, independently of the lift chosen. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

abbrev liftGerm (p : E) : stalk (B.induced E).R p →+* scalars D p :=
  (iso D p).symm.toRingHom

abbrev coefficient (x : P) : Coeff (B.induced E).R P →+* scalars D x.val :=
  (liftGerm D x.val).comp (germ (B.induced E).R x.property)

theorem coefficient_res (i : Q ≤ P) (x : Q) (r : Coeff (B.induced E).R P) :
    coefficient D x (ρ (B.induced E).R i r) = coefficient D (⟨x.val,i x.property⟩ : P) r := by
  rw [coefficient,coefficient,RingHom.comp_apply,RingHom.comp_apply,StalkRing.restrict]

theorem coefficient_eq (x : cut E U) (r : Coeff S U) :
    let _ := StalkRing.ring D x.val.val
    coefficient D x (scalar D E U r) =
      Ideal.Quotient.mk (along D E x.val.val) (germ S (show x.val.val ∈ U from x.property) r) := by
  let _ := StalkRing.ring D x.val.val
  apply (iso D x.val).injective
  change iso D x.val ((iso D x.val).symm _) = _
  rw [RingEquiv.apply_symm_apply,show iso D x.val _ = _ from iso_mk D x.val _,toStalk_germ]

theorem at_smul (x : cut E U) (r : Coeff S U) (s : Sec M U) :
    atPoint D c (p := x.val) x.property (r • s) =
      coefficient D x (scalar D E U r) • atPoint D c (p := x.val) x.property s := by
  let _ := StalkRing.ring D x.val.val
  let _ := structureAt c M x.val.val
  rw [show coefficient D x (scalar D E U r) = _ from coefficient_eq D x r]
  unfold atPoint
  rw [← act_germ]
  rfl

theorem at_neg (hp : p.val ∈ U) (s : Sec M U) :
    atPoint D c (p := p) hp (-s) = -atPoint D c (p := p) hp s := by
  apply eq_neg_of_add_eq_zero_left
  rw [← at_add,neg_add_cancel,at_zero]
end Oka.Grauert.Restriction
