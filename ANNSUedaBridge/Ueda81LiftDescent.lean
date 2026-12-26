module

public import ANNSUedaBridge.Ueda81LiftCoincide

/-! # ANNS IV.8.1. Gluing the discrepancy on the given cover. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 485000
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

include e in
def choices (i : I) (p : C) (hi : p ∈ U i) :
    {k : K // p ∈ B.W k ∧ π k = i} :=
  ⟨_,(e.hits i p hi).choose_spec⟩

def descended (i j : I) (p : C) (hi : p ∈ U i) (hj : p ∈ U j) : Graded.Maps p n :=
  (homCycle h e.toRepresents.order).val (e.choices i p hi).val (e.choices j p hj).val p
    (e.choices i p hi).property.1 (e.choices j p hj).property.1

theorem descended_eval (i j : I) (p : C) (hi : p ∈ U i) (hj : p ∈ U j)
    (k l : K) (hk : p ∈ B.W k) (hl : p ∈ B.W l) (a : π k = i) (b : π l = j) :
    e.descended h i j p hi hj = (homCycle h e.toRepresents.order).val k l p hk hl :=
  e.change_indices h (e.choices i p hi).val (e.choices j p hj).val k l p
    (e.choices i p hi).property.1 (e.choices j p hj).property.1 hk hl
    ((e.choices i p hi).property.2.trans a.symm) ((e.choices j p hj).property.2.trans b.symm)

theorem descended_regular (i j : I) :
    (Graded.homSheaf C n).pred (U := U i ⊓ U j)
      (fun p => e.descended h i j p.val p.property.1 p.property.2) := by
  apply (Graded.homSheaf C n).locality
  intro p
  obtain ⟨k,hk,a⟩ := e.hits i p.val p.property.1
  obtain ⟨l,hl,b⟩ := e.hits j p.val p.property.2
  have hki : B.W k ≤ U i := a ▸ e.le k
  have hlj : B.W l ≤ U j := b ▸ e.le l
  let r : B.W k ⊓ B.W l ⟶ U i ⊓ U j := homOfLE (inf_le_inf hki hlj)
  refine ⟨B.W k ⊓ B.W l,⟨hk,hl⟩,r,?_⟩
  have eq : (fun q : ↥(B.W k ⊓ B.W l) =>
      e.descended h i j q.val (hki q.property.1) (hlj q.property.2)) =
      (fun q : ↥(B.W k ⊓ B.W l) => (homCycle h e.toRepresents.order).val k l q.val q.property.1 q.property.2) :=
    funext fun q : ↥(B.W k ⊓ B.W l) => e.descended_eval h i j q.val (hki q.property.1) (hlj q.property.2)
      k l q.property.1 q.property.2 a b
  exact (congrArg ((Graded.homSheaf C n).pred (U := B.W k ⊓ B.W l)) eq).mpr
    ((homCycle h e.toRepresents.order).regular k l)

def onCover (hu : iSup U = ⊤) : Cycle (Graded.homSheaf C n) U where
  total := hu
  val := e.descended h
  regular := e.descended_regular h
  add i j k p hi hj hk :=
    (homCycle h e.toRepresents.order).add (e.choices i p hi).val (e.choices j p hj).val
      (e.choices k p hk).val p (e.choices i p hi).property.1
      (e.choices j p hj).property.1 (e.choices k p hk).property.1

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
