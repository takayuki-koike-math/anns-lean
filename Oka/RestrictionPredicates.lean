module

public import Oka.RestrictionAction

/-! Local representatives of reduced scalar germs and reduced module values on an arbitrary subset. -/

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

def scalarLocal (E : Set Y) :
    TopCat.PrelocalPredicate (X := TopCat.of E) (fun p => scalars D p) where
  pred {P} v := ∃ (U : Opens Y) (k : ∀ x : P, x.val.val ∈ U) (r : Coeff S U),
    ∀ x : P, coefficient D (⟨x.val,k x⟩ : cut E U) (scalar D E U r) = v x
  res i _ hv := by
    obtain ⟨U,k,r,h⟩ := hv
    exact ⟨U,fun x => k ⟨x.val,i.le x.property⟩,r,fun x => h ⟨x.val,i.le x.property⟩⟩

theorem local_scalar (r : Coeff (B.induced E).R P) :
    (scalarLocal D E).sheafify.pred (U := P) (fun x => coefficient D x r) := by
  intro p
  obtain ⟨U,_,s,Q,i,j,hq,e⟩ := lift_scalar D r p.property
  refine ⟨Q,hq,homOfLE i,U,fun x => j x.property,s,fun x => ?_⟩
  rw [← coefficient_res D j x,← e,coefficient_res]
  rfl

def localSection (M : SheafOfModules.{0} S) (E : Set Y) :
    TopCat.PrelocalPredicate (X := TopCat.of E) (fun p => Value D c M p) where
  pred {P} v := ∃ (U : Opens Y) (k : ∀ x : P, x.val.val ∈ U) (s : Sec M U),
    ∀ x : P, atPoint D c (p := x.val) (k x) s = v x
  res i _ hv := by
    obtain ⟨U,k,s,h⟩ := hv
    exact ⟨U,fun x => k ⟨x.val,i.le x.property⟩,s,fun x => h ⟨x.val,i.le x.property⟩⟩

abbrev Family (M : SheafOfModules.{0} S) (P : Opens E) := ∀ x : P, Value D c M x.val

abbrev actionOn (M : SheafOfModules.{0} S) (P : Opens E) :
    Module (Coeff (B.induced E).R P) (Family D c M P) :=
  let _ : ∀ x : P, Module (Coeff (B.induced E).R P) (Value D c M x.val) :=
    fun x => Module.compHom _ (coefficient D x)
  Pi.module _ _ _
end Oka.Grauert.Restriction
