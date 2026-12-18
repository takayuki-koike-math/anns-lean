module

public import Oka.ClosedQuotientSections

/-! The ring sheaf of local ambient representatives and its evaluations in the residue rings. -/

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

def restrict (i : Q ⟶ P) : sections D F P →+* sections D F Q where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,
    (pre D F E).sheafify.res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf (E : Set Y) : (Opens E)ᵒᵖ ⥤ RingCat where
  obj P := RingCat.of (sections D F P.unop)
  map i := RingCat.ofHom (restrict D F i.unop)
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

def sheaf (E : Set Y) : TopCat.Sheaf RingCat (TopCat.of E) :=
  ⟨presheaf D F E,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of E) (presheaf D F E)).mpr
    exact (TopCat.subsheafToTypes (pre D F E).sheafify).property⟩

def eval (x : P) : Coeff (sheaf D F E) P →+* Residue D F x.val.val where
  toFun s := (show sections D F P from s).val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ext {a b : Coeff (sheaf D F E) P}
    (h : ∀ x : P, eval D F x a = eval D F x b) : a = b := by
  change (show sections D F P from a) = (show sections D F P from b)
  exact Subtype.ext (funext h)

theorem eval_res (i : Q ≤ P) (x : Q) (a : Coeff (sheaf D F E) P) :
    eval D F x (ρ (sheaf D F E) i a) = eval D F (⟨x.val,i x.property⟩ : P) a := rfl

theorem comm (a b : Coeff (sheaf D F E) P) : a * b = b * a := by
  apply ext D F
  intro x
  rw [map_mul,map_mul,mul_comm]

theorem rep (a : Coeff (sheaf D F E) P) (hp : p ∈ P) :
    ∃ (Q : Opens E) (_ : p ∈ Q) (j : Q ≤ P) (U : Opens Y)
      (i : ∀ x : Q, x.val.val ∈ U) (v : Coeff S U),
      ∀ x : Q, value D F (i x) v = eval D F (⟨x.val,j x.property⟩ : P) a := by
  obtain ⟨Q,hq,j,h⟩ := (show sections D F P from a).property ⟨p,hp⟩
  exact ⟨Q,hq,j.le,h⟩
end Oka.Grauert.ClosedQuotient
