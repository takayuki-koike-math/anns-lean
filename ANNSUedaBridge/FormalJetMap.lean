module

public import ANNSUedaBridge.AmbientSheaves
public import ANNSUedaBridge.FormalUnits

/-! # ANNS IV.6.9. Completion and restriction to any finite order as sheaf maps. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace FormalCoefficient
variable {U V : Opens C} {m n : ℕ}

open AnalyticGerm

def quotient (p : C) (n : ℕ) : Stalk p.val →+* R p n := Ideal.Quotient.mk _

theorem regular_jet {a : ∀ p : U, Stalk p.val.val} (h : Regular Subtype.val a) (n : ℕ) :
    (jets C n).pred (U := U) (fun p => quotient p.val n (a p)) := by
  intro p
  obtain ⟨T,ht,hp,f,hf,he⟩ := h p
  let V := U ⊓ Realization.cut C ⟨T,ht⟩
  let r : Representative (E := ℂ × ℂ) C V := ⟨T,ht,fun q => q.property.2,f,hf⟩
  refine ⟨V,⟨p.property,hp⟩,homOfLE inf_le_left,r,?_⟩
  funext q
  exact congrArg (quotient q.val n) (he ⟨q.val,q.property.1⟩ q.property.2).symm

def jet (p : C) (n : ℕ) : AnalyticGerm.Star p.val →+ JetUnit p n where
  toFun u := Additive.ofMul (Units.map (quotient p n).toMonoidHom u.toMul)
  map_zero' := Additive.toMul.injective (Units.ext (map_one (quotient p n)))
  map_add' a b := Additive.toMul.injective (Units.ext (map_mul (quotient p n) a.toMul.val b.toMul.val))

theorem jet_regular (n : ℕ) {a : ∀ p : U, AnalyticGerm.Star p.val.val}
    (h : (along C).pred a) : (jetUnits C n).pred (U := U) (fun p => jet p.val n (a p)) :=
  ⟨regular_jet (a := fun p : U => (a p).toMul.val) h n,
   regular_jet (a := fun p : U => (a p).toMul.inv) ((along C).neg_mem h) n⟩

def complete (p : C) : AnalyticGerm.Star p.val →+ Fiber p where
  toFun u n := jet p n u
  map_zero' := funext (fun n => (jet p n).map_zero)
  map_add' u v := funext (fun n => (jet p n).map_add u v)

theorem complete_regular {a : ∀ p : U, AnalyticGerm.Star p.val.val}
    (h : (along C).pred a) : (system C).pred (U := U) (fun p => complete p.val (a p)) :=
  ⟨fun n => jet_regular n h,fun _ _ _ _ => Additive.toMul.injective (Units.ext rfl)⟩

def morphism (C : Set X) : (along C).sheaf ⟶ (system C).sheaf :=
  (along C).map (system C) complete complete_regular

end FormalCoefficient

end
end ANNS.ChapterIV.SmoothCurve
