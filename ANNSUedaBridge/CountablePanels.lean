module

public import ANNSUedaBridge.PanelBasis
public import ANNSUedaBridge.ContinuousRefinement

/-! # ANNS IV.1.40. Countably many covers, cofinal for finite covers around a compact center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

open scoped Panels
namespace Panels
variable (D : Panels C)

/-- A fixed countable supply of finite covers, with no global countability
assumption on the ambient manifold. -/
abbrev Choices :=
  {t : Finset D.Key // ∀ x ∈ C,∃ a : t,x ∈ D.basic a.val}

def choice (t : D.Choices) : Panels C := by
  classical
  let e := (Fintype.equivFin t.val).symm
  refine ⟨_,fun i => D.basic (e i).val,fun i =>
    countable_sub (D.basic_le _) (D.small _),?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := t.property x hx
  exact ⟨e.symm a,by rw [e.apply_symm_apply]; exact ha⟩

theorem refines_choice (hc : IsCompact C) (E : Panels C) :
    ∃ t : D.Choices, Nonempty (Refines (D.choice t) E) := by
  classical
  let P (a : D.Key) := ∃ j,D.basic a ≤ E.patch j
  have h (x : X) (hx : x ∈ C) : ∃ a : D.Key,x ∈ D.basic a ∧ P a := by
    obtain ⟨i,hi⟩ := D.covers x hx
    obtain ⟨j,hj⟩ := E.covers x hx
    obtain ⟨a,ha,hw⟩ := D.basic_inside (E.patch j).isOpen hj hi
    exact ⟨⟨i,a⟩,ha,j,hw⟩
  obtain ⟨s,hs,ht⟩ := D.finite_subfamily hc P h
  let e := (Fintype.equivFin s).symm
  exact ⟨⟨s,ht⟩,⟨⟨fun i => (hs _ (e i).property).choose,fun i =>
    (hs _ (e i).property).choose_spec⟩⟩⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
