module

public import ANNSUedaBridge.Ueda81LiftRefinement

/-! # ANNS IV.8.1. Coordinates of local linear lifts and of the reduced source. -/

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

omit [T2Space X] in
theorem frame_value (k : K) (h : V ≤ B.W k) (p : V) :
    ((L (π k)).app (h.trans (e.le k)) (D.localFrame (ι k)
      (fun _ hx => e.sub k (h hx)))).val p =
        Ideal.Quotient.mk _ (germ B.toCover k p.val (h p.property)) :=
  ((L (π k)).localFrame_value h (e.le k) (ι k) (fun _ hx => e.sub k hx) p).trans
    (e.top k ⟨p.val,h p.property⟩)

omit [T2Space X] in
theorem apply_value (k : K) (h : V ≤ B.W k) (a : D.extension.group V) (p : V) :
    ((L (π k)).app (h.trans (e.le k)) a).val p =
      Ideal.Quotient.mk _ ((a.val p).val ⟨ι k,e.sub k (h p.property)⟩) *
        Ideal.Quotient.mk _ (germ B.toCover k p.val (h p.property)) := by
  let d : V ≤ D.line.patches C (ι k) := fun _ hx => e.sub k (h hx)
  conv_lhs => rw [← D.expansion a (ι k) d,(L (π k)).on_scale]
  exact congrArg (Ideal.Quotient.mk _ ((a.val p).val ⟨ι k,e.sub k (h p.property)⟩) * ·)
    (e.frame_value k h p)

omit [T2Space X] in
theorem conormal_value (k : K) (p : V) (hk : p.val ∈ B.W k)
    (a : D.extension.group V) :
    D.conormal a p = (a.val p).val ⟨ι k,e.sub k hk⟩ • Graded.basis B p.val k hk := by
  apply Subtype.ext
  change (D.firstMorphism.apply a).val p =
    (a.val p).val ⟨ι k,e.sub k hk⟩ • (Graded.basis B p.val k hk).val
  rw [D.firstMorphism.apply_value a p (ι k) (e.sub k hk),firstMorphism_images,
    ← e.toRepresents.first_value k p.val hk,Algebra.smul_def]
  rfl

omit [T2Space X] in
theorem frame_conormal (k : K) (h : V ≤ B.W k) (p : V) :
    D.conormal (D.localFrame (ι k) (fun _ hx => e.sub k (h hx))) p =
      Graded.basis B p.val k (h p.property) := by
  rw [e.conormal_value k p (h p.property)]
  change (D.frameAt (ι k) p.val (e.sub _ (h p.property))).val
    ⟨ι k,e.sub _ (h p.property)⟩ • _ = _
  rw [D.frame_self,one_smul]

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
