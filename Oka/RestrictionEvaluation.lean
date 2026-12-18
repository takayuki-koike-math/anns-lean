module

public import Oka.RestrictionSheaf

/-! Evaluation in the quotient stalk at each point detects equality of restricted sections and intertwines the induced scalar action. -/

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

def value (x : P) : Sec (sheaf D c M E) P →+ Value D c M x.val where
  toFun s := (show Space D c M P from s).val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext {s t : Sec (sheaf D c M E) P} (h : ∀ x : P, value D c x s = value D c x t) :
    s = t := by
  change (show Space D c M P from s) = (show Space D c M P from t)
  exact Subtype.ext (funext h)

theorem value_smul (x : P) (a : Coeff (B.induced E).R P) (s : Sec (sheaf D c M E) P) :
    value D c x (a • s) = coefficient D x a • value D c x s := rfl

theorem value_res (i : Q ≤ P) (x : Q) (s : Sec (sheaf D c M E) P) :
    value D c x (rst _ i s) = value D c (⟨x.val,i x.property⟩ : P) s := rfl

def restrict (E : Set Y) (s : Sec M U) : Sec (sheaf D c M E) (cut E U) :=
  ⟨fun x => atPoint D c (p := x.val) x.property s,
    TopCat.PrelocalPredicate.sheafifyOf (P := localSection D c M E)
      ⟨U,fun x => x.property,s,fun _ => rfl⟩⟩

theorem value_restrict (s : Sec M U) (x : cut E U) :
    value D c x (restrict D c E s) = atPoint D c (p := x.val) x.property s := rfl

theorem local_rep (s : Sec (sheaf D c M E) P) (hp : p ∈ P) :
    ∃ (L : Opens E) (i : L ≤ P), p ∈ L ∧
      ∃ (U : Opens Y) (h : L ≤ cut E U) (t : Sec M U),
        rst _ i s = rst _ h (restrict D c E t) := by
  obtain ⟨L,l,i,U,u,t,k⟩ := (show Space D c M P from s).property ⟨p,hp⟩
  exact ⟨L,i.le,l,U,fun y hy => u ⟨y,hy⟩,t,ext D c fun x => (k x).symm⟩
end Oka.Grauert.Restriction
