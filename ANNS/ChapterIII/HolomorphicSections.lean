module

public import ANNS.ChapterIII.OkaFirst
public import Oka.SectionValues
public import Oka.Relations

/-! # ANNS III.1.41. Sections really are holomorphic functions on the indicated open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Holomorphic
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf
open Coherence
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Opens E} {U W : Opens Ω} {p : Ω}

abbrev sheaf (Ω : Opens E) : RingSheaf Ω := structureSheaf (E := E) Ω

/-- Functions on the domain itself. Representatives outside V are immaterial. -/
def functions (V : Opens E) : Subring (V → ℂ) where
  carrier := {f | ∃ g : E → ℂ, AnalyticOnNhd ℂ g V ∧ ∀ x : V, g x = f x}
  zero_mem' := ⟨0,fun _ _ ↦ analyticAt_const,fun _ ↦ rfl⟩
  one_mem' := ⟨1,fun _ _ ↦ analyticAt_const,fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,e⟩ ⟨g,hg,d⟩
    exact ⟨f+g,fun p h ↦ (hf p h).add (hg p h),fun x ↦ congrArg₂ (· + ·) (e x) (d x)⟩
  neg_mem' := by
    rintro _ ⟨f,hf,e⟩
    exact ⟨-f,fun p h ↦ (hf p h).neg,fun x ↦ congrArg Neg.neg (e x)⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,e⟩ ⟨g,hg,d⟩
    exact ⟨f*g,fun p h ↦ (hf p h).mul (hg p h),fun x ↦ congrArg₂ (· * ·) (e x) (d x)⟩

abbrev Hol (V : Opens E) := ↥(functions V)

def ofAnalytic {V : Opens E} (g : E → ℂ) (hg : AnalyticOnNhd ℂ g V) : Hol V :=
  ⟨fun x ↦ g x, g, hg, fun _ ↦ rfl⟩

def repr {V : Opens E} (f : Hol V) : E → ℂ := f.property.choose

theorem analytic {V : Opens E} (f : Hol V) : AnalyticOnNhd ℂ (repr f) V :=
  f.property.choose_spec.1

@[simp] theorem value {V : Opens E} (f : Hol V) (x : V) : repr f x.val = f.val x :=
  f.property.choose_spec.2 x

theorem ofAnalytic_repr {V : Opens E} (f : Hol V) : ofAnalytic (repr f) (analytic f) = f :=
  Subtype.ext (funext (value f))

theorem repr_ofAnalytic {V : Opens E} (g : E → ℂ) (hg : AnalyticOnNhd ℂ g V) :
    EqOn (repr (ofAnalytic g hg)) g V := fun x hx ↦ value _ ⟨x,hx⟩

def eval {V : Opens E} (x : V) : Hol V →+* ℂ where
  toFun f := f.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [FiniteDimensional ℂ E]

theorem mem_iff (V : Opens E) (f : V → ℂ) :
    f ∈ functions V ↔ ∃ g : E → ℂ, DifferentiableOn ℂ g V ∧ ∀ x : V, g x = f x := by
  constructor
  · rintro ⟨g,hg,e⟩
    exact ⟨g,hg.differentiableOn,e⟩
  · rintro ⟨g,hg,e⟩
    exact ⟨g,Oka.Cauchy.analyticOnNhd_of_differentiableOn V.isOpen hg,e⟩

def sections (Ω : Opens E) (U : Opens Ω) :
    Coeff (sheaf Ω) U ≃+* Hol (ambientOpen Ω U) where
  toFun s := ofAnalytic (functionOfSection Ω U s) (functionOfSection_analytic Ω U s)
  invFun f := sectionOfAnalytic Ω U (repr f) (analytic f)
  left_inv s := by
    apply section_ext_value
    intro x
    exact (repr_ofAnalytic _ (functionOfSection_analytic Ω U s)
      (show x.val.val ∈ ambientOpen Ω U from ⟨_,x.property,rfl⟩)).trans
        (functionOfSection_value Ω U s x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact (functionOfSection_sectionOfAnalytic Ω U (repr f) (analytic f) x.property).trans
      (value f x)
  map_mul' s t := by
    apply Subtype.ext
    funext x
    obtain ⟨_,x,hx,rfl⟩ := x
    exact (functionOfSection_value Ω U (s*t) ⟨x,hx⟩).trans
      ((map_mul (sectionValue (E := E) (D := Ω) (U := U) ⟨x,hx⟩) s t).trans
        (congrArg₂ (· * ·) (functionOfSection_value Ω U s ⟨x,hx⟩)
          (functionOfSection_value Ω U t ⟨x,hx⟩)).symm)
  map_add' s t := by
    apply Subtype.ext
    funext x
    obtain ⟨_,x,hx,rfl⟩ := x
    exact (functionOfSection_value Ω U (s+t) ⟨x,hx⟩).trans
      ((map_add (sectionValue (E := E) (D := Ω) (U := U) ⟨x,hx⟩) s t).trans
        (congrArg₂ (· + ·) (functionOfSection_value Ω U s ⟨x,hx⟩)
          (functionOfSection_value Ω U t ⟨x,hx⟩)).symm)

theorem sections_apply (s : Coeff (sheaf Ω) U) (x : U) :
    (sections Ω U s).val ⟨x.val, x.val, x.property, rfl⟩ = sectionValue x s :=
  functionOfSection_value Ω U s x

theorem sections_restrict (s : Coeff (sheaf Ω) U) (h : W ≤ U) (x : W) :
    (sections Ω W (Oka.Transfer.ρ (sheaf Ω) h s)).val ⟨x.val,x.val,x.property,rfl⟩ =
      (sections Ω U s).val ⟨x.val,x.val,h x.property,rfl⟩ :=
  (sections_apply _ x).trans ((sectionValue_res (homOfLE h) s x).trans
    (sections_apply s ⟨x.val,h x.property⟩).symm)

end ANNS.ChapterIII.Holomorphic
