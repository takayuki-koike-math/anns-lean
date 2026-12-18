module

public import Oka.ClosedQuotientResidue
public import Mathlib.Topology.Sheaves.LocalPredicate

/-! Local representatives of sections with values in quotient rings form a subring of the product. -/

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

def pre (E : Set Y) :
    TopCat.PrelocalPredicate (X := TopCat.of E) (fun p => Residue D F p.val) where
  pred {P} s := ∃ (U : Opens Y) (i : ∀ x : P, x.val.val ∈ U) (v : Coeff S U),
    ∀ x : P, value D F (i x) v = s x
  res i _ h := by
    obtain ⟨U,k,v,e⟩ := h
    exact ⟨U,fun x => k ⟨x.val,i.le x.property⟩,v,fun x => e ⟨x.val,i.le x.property⟩⟩

def sections (P : Opens E) : Subring (∀ x : P, Residue D F x.val.val) where
  carrier := {s | (pre D F E).sheafify.pred (U := P) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := pre D F E)
    ⟨⊤,fun _ => trivial,0,fun _ => map_zero _⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := pre D F E)
    ⟨⊤,fun _ => trivial,1,fun _ => map_one _⟩
  neg_mem' := by
    intro s hs x
    obtain ⟨Q,hq,j,U,i,v,e⟩ := hs x
    refine ⟨Q,hq,j,U,i,-v,fun y => ?_⟩
    exact (map_neg _ _).trans (congrArg Neg.neg (e y))
  add_mem' := by
    intro s t hs ht
    let H := pre D F E
    apply H.sheafify_inductionOn₂' H H (fun a b => a + b) ?_ hs ht
    rintro L Q s t ⟨U,i,v,h⟩ ⟨V,j,w,k⟩
    let l (x : ↥(L ⊓ Q)) : L := ⟨x.val,x.property.1⟩
    let r (x : ↥(L ⊓ Q)) : Q := ⟨x.val,x.property.2⟩
    refine ⟨U ⊓ V,fun x => ⟨i (l x),j (r x)⟩,
      ρ S inf_le_left v + ρ S inf_le_right w,fun x => ?_⟩
    rw [map_add,value_res,value_res]
    exact congrArg₂ (· + ·) (h (l x)) (k (r x))
  mul_mem' := by
    intro s t hs ht
    let H := pre D F E
    apply H.sheafify_inductionOn₂' H H (fun a b => a * b) ?_ hs ht
    rintro L Q s t ⟨U,i,v,h⟩ ⟨V,j,w,k⟩
    let l (x : ↥(L ⊓ Q)) : L := ⟨x.val,x.property.1⟩
    let r (x : ↥(L ⊓ Q)) : Q := ⟨x.val,x.property.2⟩
    refine ⟨U ⊓ V,fun x => ⟨i (l x),j (r x)⟩,
      ρ S inf_le_left v * ρ S inf_le_right w,fun x => ?_⟩
    rw [map_mul,value_res,value_res]
    exact congrArg₂ (· * ·) (h (l x)) (k (r x))
end Oka.Grauert.ClosedQuotient
