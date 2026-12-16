module

public import Oka.AnalyticRingStalk
public import Oka.GlobalConstants

/-! Evaluation of a ring germ at its centre and the residue field of an analytic thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


theorem evaluated (x : stalk S p) :
    ∃ z : ℂ, ∀ (U : Opens Y) (h : p ∈ U) (a : Coeff S U), germ S h a = x →
      z = B.ev ⟨p,h⟩ (D.map U a) := by
  obtain ⟨V,_,hv,b,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  refine ⟨B.ev ⟨p,hv⟩ (D.map V b),?_⟩
  intro U h a e
  obtain ⟨W,hw,i,j,he⟩ := common e
  have r := congrArg (fun t => B.ev ⟨p,hw⟩ (D.map W t)) he
  rw [D.map_res,D.map_res,B.res,B.res] at r
  exact r.symm

def val (x : stalk S p) := (evaluated D x).choose

theorem val_germ (h : p ∈ U) (a : Coeff S U) :
    val D (germ S h a) = B.ev ⟨p,h⟩ (D.map U a) :=
  (evaluated D _).choose_spec U h a rfl

def eval (p : Y) : stalk S p →+* ℂ where
  toFun := val D
  map_one' := by
    have e := val_germ D (show p ∈ (⊤ : Opens Y) from trivial) 1
    rwa [map_one,map_one,map_one] at e
  map_mul' x y := by
    obtain ⟨U,h,a,b,rfl,rfl⟩ := pair x y
    rw [← map_mul,val_germ,val_germ,val_germ,map_mul,map_mul]
  map_zero' := by
    have e := val_germ D (show p ∈ (⊤ : Opens Y) from trivial) 0
    rwa [map_zero,map_zero,map_zero] at e
  map_add' x y := by
    obtain ⟨U,h,a,b,rfl,rfl⟩ := pair x y
    rw [← map_add,val_germ,val_germ,val_germ,map_add,map_add]

theorem eval_germ (h : p ∈ U) (a : Coeff S U) :
    eval D p (germ S h a) = B.ev ⟨p,h⟩ (D.map U a) := val_germ D h a

theorem eval_global (p : Y) (a : Coeff S ⊤) :
    eval D p (global S p a) = Parameter.value D a p := eval_germ D _ _

theorem eval_reduce (x : stalk S p) :
    eval B.trivialThickening p (reduce D p x) = eval D p x := by
  obtain ⟨V,_,hv,a,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [reduce_germ,eval_germ,eval_germ]
  rfl

theorem eval_surjective (b : Atlas B) (p : Y) : Function.Surjective (eval D p) := by
  intro z
  obtain ⟨x,hx⟩ := reduce_onto D p (global B.R p (b.scalars z))
  exact ⟨x,by rw [← eval_reduce,hx,global,eval_germ]; exact b.ev_scalars z _⟩
end Oka.Grauert.StalkRing
