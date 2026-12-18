module

public import Oka.RestrictionPredicates

/-! Sections on the subset are locally represented by sections of the ambient module. Closure under scalar multiplication uses local lifts through the nilpotent thickening. -/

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

def sections (M : SheafOfModules.{0} S) (P : Opens E) :
    let _ := actionOn D c M P
    Submodule (Coeff (B.induced E).R P) (Family D c M P) :=
  let _ := actionOn D c M P
  {
    carrier := {s | (localSection D c M E).sheafify.pred (U := P) s}
    zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := localSection D c M E)
      ⟨⊤,fun _ => trivial,0,fun x => at_zero D c (p := x.val) trivial⟩
    add_mem' := by
      intro s t hs ht
      let H := localSection D c M E
      apply H.sheafify_inductionOn₂' H H (fun a b => a + b) ?_ hs ht
      rintro L Q s t ⟨U,i,v,h⟩ ⟨V,j,w,k⟩
      let l (x : ↥(L ⊓ Q)) : L := ⟨x.val,x.property.1⟩
      let r (x : ↥(L ⊓ Q)) : Q := ⟨x.val,x.property.2⟩
      refine ⟨U ⊓ V,fun x => ⟨i (l x),j (r x)⟩,
        rst M inf_le_left v + rst M inf_le_right w,fun x => ?_⟩
      rw [at_add,at_res,at_res]
      exact congrArg₂ (· + ·) (h (l x)) (k (r x))
    smul_mem' := by
      intro a t ht
      let H := localSection D c M E
      apply (scalarLocal D E).sheafify_inductionOn₂' H H (fun a b => a • b) ?_
        (local_scalar D a) ht
      rintro L Q s t ⟨U,i,v,h⟩ ⟨V,j,w,k⟩
      let l (x : ↥(L ⊓ Q)) : L := ⟨x.val,x.property.1⟩
      let r (x : ↥(L ⊓ Q)) : Q := ⟨x.val,x.property.2⟩
      let m (x : ↥(L ⊓ Q)) : cut E (U ⊓ V) := ⟨x.val,i (l x),j (r x)⟩
      refine ⟨U ⊓ V,fun x => (m x).property,
        ρ S (inf_le_left : U ⊓ V ≤ U) v • rst M (inf_le_right : U ⊓ V ≤ V) w,fun x => ?_⟩
      rw [at_smul D c (m x),at_res,scalar_res,coefficient_res]
      exact congrArg₂ (fun a b => a • b) (h (l x)) (k (r x))
  }
end Oka.Grauert.Restriction
