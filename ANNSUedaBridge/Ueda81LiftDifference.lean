module

public import ANNSUedaBridge.Ueda81LiftEvaluation

/-! # ANNS IV.8.1. The Hom-valued comparison evaluates to the difference on every section. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData
open CategoryTheory.Limits Opposite
variable {D : FlatData C J} {F : D.DefiningMap n}
    {V W T : Opens C} {U : I → Opens C}


namespace Realizes

variable [T2Space X] {π : K → I} {L : ∀ i,LiftOn F (U i)} (e : Realizes L B ι π)

variable (h : interior C = ∅)

/-- Evaluation of the refined cocycle on any local section of j⁻¹E. -/
theorem on_section (i j : K) (hi : V ≤ B.W i) (hj : V ≤ B.W j)
    (a : D.extension.group V) (p : V) :
    ((homCycle h e.toRepresents.order).val i j p.val (hi p.property) (hj p.property)
      (D.conormal a p)).val =
        ((L (π j)).app (hj.trans (e.le j)) a).val p -
          ((L (π i)).app (hi.trans (e.le i)) a).val p := by
  let z := (a.val p).val ⟨ι i,e.sub i (hi p.property)⟩
  let q := Ideal.Quotient.mk (ideal C p.val.val ^ (n+1+1+1))
  rw [e.apply_value i hi a p,e.apply_value j hj a p,
    e.conormal_value i p (hi p.property),map_smul]
  have val (u : Graded.Piece p.val (n+1)) :
      (z • u).val = q z * u.val := by
    change z • u.val = _
    rw [Algebra.smul_def]
    rfl
  rw [val,homCycle_value h e.toRepresents.order i j p.val (hi p.property) (hj p.property),
    (a.val p).property (ι i) (ι j) (e.sub _ (hi p.property)) (e.sub _ (hj p.property)),
    D.coefficient,← e.transition i j p.val ⟨hi p.property,hj p.property⟩,map_sub,
    map_mul,map_mul,mul_sub,← mul_assoc]

theorem on_nearby (i j : K) (hi : V ≤ U (π i)) (hj : V ≤ U (π j))
    (a : D.extension.group V) (p : V) (hpi : p.val ∈ B.W i) (hpj : p.val ∈ B.W j) :
    ((homCycle h e.toRepresents.order).val i j p.val hpi hpj (D.conormal a p)).val =
      ((L (π j)).app hj a).val p - ((L (π i)).app hi a).val p := by
  let W := V ⊓ (B.W i ⊓ B.W j)
  let l : W ≤ V := inf_le_left
  let q : W := ⟨p.val,p.property,hpi,hpj⟩
  let b := D.extension.resHom (homOfLE l) a
  have v := e.on_section h i j (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right) b q
  have eq : D.conormal b q = D.conormal a p :=
    Subtype.ext (congrArg (fun g : (idealJets C 0).group W => g.val q)
      (D.firstMorphism.natural l a))
  rw [eq] at v
  exact v.trans (congrArg₂ (· - ·) ((L (π j)).restrict_value l hj a q)
    ((L (π i)).restrict_value l hi a q))

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
