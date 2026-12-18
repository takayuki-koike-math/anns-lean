module

public import Oka.EvaluatedSheaf

/-! The canonical reduction map onto locally represented functions, with continuity and local lifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (e : Evaluated R) {U V P Q : Opens X}

def value (x : U) : Coeff e.sheaf U →+* ℂ where
  toFun s := (show e.sections U from s).val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem represents (s : Coeff e.sheaf U) (x : U) :
    ∃ (V : Opens X) (i : V ≤ U), x.val ∈ V ∧
      ∃ t : Coeff R V, ∀ y : V, e.ev y t = e.value ⟨y.val,i y.property⟩ s := by
  obtain ⟨V,hv,i,t,h⟩ := (show e.sections U from s).property x
  exact ⟨V,i.le,hv,t,h⟩

def functions : Functions X where
  R := e.sheaf
  ev := fun x => e.value x
  res := fun _ _ _ => rfl
  ext := by
    intro U s t h
    change (show e.sections U from s) = (show e.sections U from t)
    exact Subtype.ext (funext h)
  cont := by
    intro U s
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V,i,hv,t,h⟩ := e.represents s x
    let L := {y : U | y.val ∈ V}
    have k : ContinuousOn (fun y : U => e.value y s) L := by
      rw [continuousOn_iff_continuous_domRestrict]
      have d : L.domRestrict (fun y : U => e.value y s) =
          fun y : L => e.ev ⟨y.val.val,y.property⟩ t :=
        funext (fun y => (h ⟨y.val.val,y.property⟩).symm)
      rw [d]
      exact (e.continuous t).comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    exact k.continuousAt ((V.isOpen.preimage continuous_subtypeVal).mem_nhds hv)

def red (U : Opens X) : Coeff R U →+* Coeff e.functions.R U where
  toFun s := (⟨fun x => e.ev x s,TopCat.PrelocalPredicate.sheafifyOf (P := e.localFunction)
    ⟨s,fun _ => rfl⟩⟩ : e.sections U)
  map_zero' := e.functions.ext fun x => map_zero (e.ev x)
  map_one' := e.functions.ext fun x => map_one (e.ev x)
  map_add' a b := e.functions.ext fun x => map_add (e.ev x) a b
  map_mul' a b := e.functions.ext fun x => map_mul (e.ev x) a b

theorem red_ev (x : U) (s : Coeff R U) : e.functions.ev x (e.red U s) = e.ev x s := rfl

theorem red_res (i : V ≤ U) (s : Coeff R U) :
    e.red V (ρ R i s) = ρ e.functions.R i (e.red U s) :=
  e.functions.ext fun x => e.res i x s

def π : R ⟶ e.functions.R where
  hom := {
    app P := RingCat.ofHom (e.red P.unop)
    naturality := by
      intro U V i
      apply RingCat.hom_ext
      exact RingHom.ext fun s => e.red_res i.unop.le s }

theorem red_onto (s : Coeff e.functions.R U) (x : X) (h : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ t : Coeff R V, e.red V t = ρ e.functions.R i s := by
  obtain ⟨V,i,hv,t,l⟩ := e.represents s ⟨x,h⟩
  exact ⟨V,i,hv,t,e.functions.ext l⟩
end Oka.Grauert.Evaluated
