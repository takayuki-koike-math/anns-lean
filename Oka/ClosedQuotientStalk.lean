module

public import Oka.ClosedQuotientGerms

/-! Evaluation at a point identifies the actual ring stalk with the ambient quotient ring. -/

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

theorem comparison (h : OpenMembership F) (p : E) :
    ∃ e : stalk (sheaf D F E) p ≃+* Residue D F p.val,
      ∀ (P : Opens E) (hp : p ∈ P) (a : Coeff (sheaf D F E) P),
        e (germ (sheaf D F E) hp a) = eval D F (⟨p,hp⟩ : P) a := by
  refine StalkModel.equiv (A := Residue D F p.val) (sheaf D F E).obj p
    (fun P hp a => eval D F (⟨p,hp⟩ : P) a) ?_ ?_ ?_ ?_ ?_
  · intro P Q i hp a
    rfl
  · intro P hp a b e
    obtain ⟨L,hl,i,k⟩ := equal_near D F h hp a b e
    exact ⟨L,hl,homOfLE i,k⟩
  · exact residue_repr D F p
  · exact fun P hp a b => map_add (eval D F (⟨p,hp⟩ : P)) a b
  · exact fun P hp a b => map_mul (eval D F (⟨p,hp⟩ : P)) a b

def stalkEquiv (h : OpenMembership F) (p : E) :
    stalk (sheaf D F E) p ≃+* Residue D F p.val := (comparison D F h p).choose

theorem stalkEquiv_germ (h : OpenMembership F) (hp : p ∈ P) (a : Coeff (sheaf D F E) P) :
    stalkEquiv D F h p (germ (sheaf D F E) hp a) = eval D F (⟨p,hp⟩ : P) a :=
  (comparison D F h p).choose_spec P hp a

theorem germ_eq_zero (h : OpenMembership F) (hp : p ∈ P) (a : Coeff (sheaf D F E) P) :
    germ (sheaf D F E) hp a = 0 ↔ eval D F (⟨p,hp⟩ : P) a = 0 := by
  rw [← (stalkEquiv D F h p).injective.eq_iff,stalkEquiv_germ,map_zero]
end Oka.Grauert.ClosedQuotient
