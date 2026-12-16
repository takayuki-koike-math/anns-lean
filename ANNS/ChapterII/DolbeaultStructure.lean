module

public import ANNS.ChapterII.PlaneHolomorphicSections
public import ANNS.ChapterII.RingedAnalytic
public import ANNS.ChapterII.UnderlyingGlobal

/-! # ANNS Exercise II.1. Identify the kernel with the holomorphic structure sheaf of II.3.90 on every open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.PlaneDolbeault

open FunctionRegularity SheafModules OrderedCech OrderedCech.Comparison Ringed Ringed.Functions
open scoped ContDiff Manifold
attribute [local instance] has_ext sections_additive
variable {Ω : Opens ℂ} {U V : Opens (TopCat.of Ω)}

theorem analytic_ring_iff (f : U → ℂ) :
    f ∈ (holomorphic Ω).ring U ↔
      DifferentiableOn ℂ (extFun f) (Set.range (coord (U := U))) := by
  constructor
  · intro h
    rintro _ ⟨x,rfl⟩
    let g : (holomorphic Ω).ring U := ⟨f,h⟩
    exact ((Origin.ambient_analytic x.property g).differentiableAt.congr_of_eventuallyEq
      (pull_eq f (Origin.ambient g) x (fun y ↦ (Origin.ambient_apply g y).symm))).differentiableWithinAt
  · intro h
    apply TopCat.PrelocalPredicate.sheafifyOf (P := (holomorphic Ω).represents)
    refine ⟨fun y ↦ extFun f y.val,fun x ↦ ⟨?_,ext_coord f x⟩⟩
    exact (Origin.good_iff _ _).mpr
      (h.differentiableAt ((coord_range U).mem_nhds (Set.mem_range_self x)))

abbrev analytic (Ω : Opens ℂ) : AbSheaf (TopCat.of Ω) :=
  let R := (holomorphic Ω).toFunctionRegularity.sheaf
  (Underlying.forgetAb R).obj (Regular R)

def analyticValue (U : Opens (TopCat.of Ω)) :
    (O Ω).val.obj (op U) →+ (holomorphic Ω).ring U where
  toFun f := ⟨value f,(analytic_ring_iff _).mpr ((holomorphic_sections _).mp ⟨f,rfl⟩)⟩
  map_zero' := by
    apply Subtype.ext
    exact congrArg (fun g : (smooth Ω).ring U ↦ g.val) (map_zero ((kernel.ι (d Ω)).val.app (op U)).hom)
  map_add' f g := by
    apply Subtype.ext
    exact congrArg (fun g : (smooth Ω).ring U ↦ g.val) (map_add ((kernel.ι (d Ω)).val.app (op U)).hom f g)

theorem analyticValue_bijective (U : Opens (TopCat.of Ω)) :
    Function.Bijective (analyticValue U) := by
  constructor
  · exact fun _ _ e ↦ value_injective U (congrArg (fun t : (holomorphic Ω).ring U ↦ t.val) e)
  · intro g
    obtain ⟨f,hf⟩ := (holomorphic_sections g.val).mpr ((analytic_ring_iff _).mp g.property)
    exact ⟨f,Subtype.ext hf⟩

def analyticSections (U : Opens (TopCat.of Ω)) :
    (O Ω).val.obj (op U) ≃+ (holomorphic Ω).ring U :=
  AddEquiv.ofBijective _ (analyticValue_bijective U)

def analyticPresheaf (Ω : Opens ℂ) : (O Ω).val.presheaf ≅ (analytic Ω).obj := by
  let e (U : (Opens (TopCat.of Ω))ᵒᵖ) :
      (O Ω).val.presheaf.obj U ≅ (analytic Ω).obj.obj U :=
    { hom := AddCommGrpCat.ofHom (analyticSections U.unop).toAddMonoidHom
      inv := AddCommGrpCat.ofHom (analyticSections U.unop).symm.toAddMonoidHom
      hom_inv_id := ConcreteCategory.hom_ext _ _ (analyticSections U.unop).symm_apply_apply
      inv_hom_id := ConcreteCategory.hom_ext _ _ (analyticSections U.unop).apply_symm_apply }
  exact NatIso.ofComponents e fun i ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (funext (value_res i.unop s))

def analyticIso (Ω : Opens ℂ) :
    (SheafOfModules.toSheaf (scalars Ω).sheaf).obj (O Ω) ≅ analytic Ω where
  hom := ⟨(analyticPresheaf Ω).hom⟩
  inv := ⟨(analyticPresheaf Ω).inv⟩
  hom_inv_id := by ext1; exact (analyticPresheaf Ω).hom_inv_id
  inv_hom_id := by ext1; exact (analyticPresheaf Ω).inv_hom_id

end ANNS.ChapterII.PlaneDolbeault
