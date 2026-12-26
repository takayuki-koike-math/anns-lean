module

public import ANNSUedaBridge.Ueda81CoordinateLift
public import ANNSUedaBridge.Ueda81LiftUnique

/-! # ANNS IV.8.1. Proposition IV.8.1 with all choices of local linear lifts. -/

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


variable [T2Space X] (hs : Smooth C) (hc : IsCompact C)
    (F : D.DefiningMap n)

include hs hc in
theorem difference_exists (hu : iSup U = ⊤) (L : ∀ i,LiftOn F (U i)) :
    ∃! c : Cycle (Graded.homSheaf C n) U, Difference L c := by
  obtain ⟨_,_,B,ι,π,e⟩ := realizes_exists hs hc hu L
  exact ⟨e.onCover (empty hs hc) hu,e.onCover_formula _ _,fun _ d =>
    e.unique d (e.onCover_formula _ _)⟩

theorem difference_class (L : ∀ i,LiftOn F (U i))
    {c : Cycle (Graded.homSheaf C n) U} (hd : Difference L c) :
    c.cohomology = F.ueda hs hc := by
  obtain ⟨_,_,B,ι,π,e⟩ := realizes_exists hs hc c.total L
  exact e.unique_class hs hc c.total hd

/-- The same class is obtained on the given open cover using every
family of linear local lifts, by evaluating ψⱼ−ψᵢ on all local sections. -/
def ComputedByLifts (F : D.DefiningMap n) (u : (Graded.homSheaf C n).HOne) : Prop :=
  ∀ {I : Type} (U : I → Opens C) (_ : iSup U = ⊤) (L : ∀ i,LiftOn F (U i)),
    ∃! c : Cycle (Graded.homSheaf C n) U, Difference L c ∧ c.cohomology = u

theorem computed : ComputedByLifts F (F.ueda hs hc) := by
  intro I U hu L
  obtain ⟨c,hc',eq⟩ := difference_exists hs hc F hu L
  exact ⟨c,⟨hc',difference_class hs hc F L hc'⟩,fun d h => eq d h.1⟩

include hs hc in
/-- The obstruction of IV.8.1 for µ=n+1. Local lifts exist on a cover.
Their differences compute the class on any cover carrying lifts. -/
theorem proposition_8_1_local :
    (∃ (I : Type) (U : I → Opens C), iSup U = ⊤ ∧ Nonempty (∀ i,LiftOn F (U i))) ∧
    ∃! u : (Graded.homSheaf C n).HOne,
      ComputedByLifts F u ∧
      (u = 0 ↔ ∃ G : D.DefiningMap (n+1), G.hom ≫ down C (Nat.le_succ n) = F.hom) := by
  have h := local_lifts hs hc F
  refine ⟨h,F.ueda hs hc,⟨computed hs hc F,F.ueda_zero_iff hs hc⟩,?_⟩
  intro v hv
  obtain ⟨I,U,hu,⟨L⟩⟩ := h
  obtain ⟨c,⟨d,hv'⟩,_⟩ := hv.1 U hu L
  exact hv'.symm.trans (difference_class hs hc F L d)

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
