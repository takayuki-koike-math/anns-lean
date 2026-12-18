module

public import Oka.SteinSubspaceSheaf

/-! A sheaf with continuous complex evaluations and the associated sheaf of locally represented functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf


/-- A sheaf of rings equipped with continuous evaluations, which may fail to detect nilpotents. -/
structure Evaluated {X : Type} [TopologicalSpace X]
    (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) where
  ev : ∀ {U : Opens X}, U → Coeff R U →+* ℂ
  res : ∀ {U V : Opens X} (i : V ≤ U) (x : V) (s : Coeff R U),
    ev x (ρ R i s) = ev ⟨x.val,i x.property⟩ s
  continuous : ∀ {U : Opens X} (s : Coeff R U), Continuous (fun x : U => ev x s)

namespace Evaluated
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (e : Evaluated R) {U V P Q : Opens X}

def localFunction : TopCat.PrelocalPredicate (X := TopCat.of X) (fun _ => ℂ) where
  pred {U} s := ∃ a : Coeff R U, ∀ x : U, e.ev x a = s x
  res i _ hs := by
    obtain ⟨a,t⟩ := hs
    exact ⟨ρ R i.le a,fun x => (e.res _ x a).trans (t _)⟩

def sections (U : Opens X) : Subring (U → ℂ) where
  carrier := {s | e.localFunction.sheafify.pred (U := U) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := e.localFunction)
    ⟨0,fun _ => map_zero _⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := e.localFunction)
    ⟨1,fun _ => map_one _⟩
  add_mem' := by
    intro s t hs ht
    apply e.localFunction.sheafify_inductionOn₂' e.localFunction e.localFunction
      (fun a b => a+b) ?_ hs ht
    rintro Y Z s t ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨ρ R inf_le_left a + ρ R inf_le_right b,fun x => ?_⟩
    rw [map_add,e.res,e.res,ha,hb]
  mul_mem' := by
    intro s t hs ht
    apply e.localFunction.sheafify_inductionOn₂' e.localFunction e.localFunction
      (fun a b => a*b) ?_ hs ht
    rintro Y Z s t ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨ρ R inf_le_left a * ρ R inf_le_right b,fun x => ?_⟩
    rw [map_mul,e.res,e.res,ha,hb]
  neg_mem' := by
    intro s hs
    apply e.localFunction.sheafify_inductionOn' (fun a => -a) ?_ hs
    rintro Y a ⟨b,hb⟩
    exact ⟨-b,fun x => (map_neg (e.ev x) b).trans (congrArg Neg.neg (hb x))⟩

def restrict (i : V ⟶ U) : e.sections U →+* e.sections V where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,
    e.localFunction.sheafify.res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : (Opens X)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (e.sections U.unop)
  map i := RingCat.ofHom (e.restrict i.unop)
  map_id _ := by ext a x; rfl
  map_comp _ _ := by ext a x; rfl

def sheaf : TopCat.Sheaf RingCat (TopCat.of X) :=
  ⟨e.presheaf,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of X) e.presheaf).mpr
    exact (TopCat.subsheafToTypes e.localFunction.sheafify).property⟩
end Evaluated
end Oka.Grauert
