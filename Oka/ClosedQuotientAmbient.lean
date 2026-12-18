module

public import Oka.ClosedQuotientSheaf

/-! Images of ambient sections on arbitrary opens of the subset, with equality tested by membership in the prescribed ideals. -/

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

def fromAmbient (i : ∀ x : P, x.val.val ∈ U) :
    Coeff S U →+* Coeff (sheaf D F E) P where
  toFun v := ⟨fun x => value D F (i x) v,TopCat.PrelocalPredicate.sheafifyOf
    (P := pre D F E) ⟨U,i,v,fun _ => rfl⟩⟩
  map_one' := ext D F fun x => (map_one (value D F (i x))).trans (map_one (eval D F x)).symm
  map_zero' := ext D F fun x => (map_zero (value D F (i x))).trans (map_zero (eval D F x)).symm
  map_add' a b := ext D F fun x =>
    map_add (value D F (i x)) a b
  map_mul' a b := ext D F fun x =>
    map_mul (value D F (i x)) a b

theorem eval_ambient (i : ∀ x : P, x.val.val ∈ U) (x : P) (a : Coeff S U) :
    eval D F x (fromAmbient D F i a) = value D F (i x) a := rfl

theorem ambient_res (i : ∀ x : P, x.val.val ∈ U) (j : Q ≤ P) (a : Coeff S U) :
    ρ (sheaf D F E) j (fromAmbient D F i a) =
      fromAmbient D F (fun x : Q => i ⟨x.val,j x.property⟩) a := rfl

theorem ambient_cut (i : ∀ x : P, x.val.val ∈ V) (j : V ≤ U) (a : Coeff S U) :
    fromAmbient D F i (ρ S j a) = fromAmbient D F (fun x => j (i x)) a :=
  ext D F fun x => value_res D F j (i x) a

theorem ambient_zero (i : ∀ x : P, x.val.val ∈ U) (a : Coeff S U) :
    fromAmbient D F i a = 0 ↔ ∀ x : P, germ S (i x) a ∈ F x.val.val := by
  constructor
  · intro h x
    rw [← value_zero D,← eval_ambient D F i,h,map_zero]
  intro h
  apply ext D F
  intro x
  rw [eval_ambient,map_zero,value_zero]
  exact h x

theorem local_ambient (a : Coeff (sheaf D F E) P) (hp : p ∈ P) :
    ∃ (Q : Opens E) (_ : p ∈ Q) (j : Q ≤ P) (U : Opens Y)
      (i : ∀ x : Q, x.val.val ∈ U) (v : Coeff S U),
      ρ (sheaf D F E) j a = fromAmbient D F i v := by
  obtain ⟨Q,hq,j,U,i,v,h⟩ := rep D F a hp
  exact ⟨Q,hq,j,U,i,v,ext D F fun x => (h x).symm⟩
end Oka.Grauert.ClosedQuotient
