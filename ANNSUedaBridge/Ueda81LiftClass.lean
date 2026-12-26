module

public import ANNSUedaBridge.Ueda81LiftDescent

/-! # ANNS IV.8.1. Computing the class with the original choice of local lifts. -/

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

variable (h : interior C = ∅) (hu : iSup U = ⊤)

theorem onCover_formula :
    Difference L (e.onCover h hu) := by
  intro i j V hi hj a p
  obtain ⟨k,hk,rfl⟩ := e.hits i p.val (hi p.property)
  obtain ⟨l,hl,rfl⟩ := e.hits j p.val (hj p.property)
  have v : (e.onCover h hu).val (π k) (π l) p.val (hi p.property) (hj p.property) =
      (homCycle h e.toRepresents.order).val k l p.val hk hl :=
    e.descended_eval h _ _ _ _ _ k l hk hl rfl rfl
  rw [v]
  exact e.on_nearby h k l hi hj a p hk hl

theorem onCover_class :
    (e.onCover h hu).cohomology = (homCycle h e.toRepresents.order).cohomology := by
  let c : Cycle (Graded.homSheaf C n) B.W := homCycle h e.toRepresents.order
  apply ((e.onCover h hu).eq_iff c c.total ⟨π,e.le⟩ ⟨id,fun _ => le_rfl⟩).mpr
  refine ⟨fun _ => 0,?_⟩
  intro i j p hi hj
  have he : (e.onCover h hu).val (π i) (π j) p (e.le i hi) (e.le j hj) =
      c.val i j p hi hj := e.descended_eval h _ _ _ _ _ i j hi hj rfl rfl
  exact (congrArg (· - c.val i j p hi hj) he).trans
    ((sub_self _).trans (sub_self (0 : Graded.Maps p n)).symm)

theorem class_formula (hs : Smooth C) (hc : IsCompact C) :
    (e.onCover (empty hs hc) hu).cohomology = F.ueda hs hc :=
  (e.onCover_class _ _).trans (F.ueda_eq hs hc e.toRepresents).symm

end Realizes

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
