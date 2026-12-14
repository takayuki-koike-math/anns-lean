module

public import ANNS.ChapterI.GaugeRefined

/-! # Composition of local gauges via the intermediate transition
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData

variable {X G ι κ τ α : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  {c : Cocycle ι X G} {d : Cocycle κ X G} {e : Cocycle τ X G}

variable [IsTopologicalGroup G]

namespace Change

def reverse (D : Change c d α) : Change d c α :=
  ⟨D.W,D.opened,D.cover,D.r,D.l,D.right,D.left,fun a x ↦ (D.ψ a x)⁻¹,fun a ↦ (D.cont a).inv⟩

theorem compatible_reverse (D : Change c d α) (h : D.Compatible) : D.reverse.Compatible := by
  intro a b x ha hb
  dsimp [reverse]
  rw [← h a b x ha hb]
  group

variable {β : Type*} (D : Change c d α) (E : Change d e β)

def compose : Change c e (α × β) where
  W p := D.W p.1 ∩ E.W p.2
  opened p := (D.opened p.1).inter (E.opened p.2)
  cover x := ⟨⟨(D.cover x).choose,(E.cover x).choose⟩,
    (D.cover x).choose_spec,(E.cover x).choose_spec⟩
  l p := D.l p.1
  r p := E.r p.2
  left p := inter_subset_left.trans (D.left p.1)
  right p := inter_subset_right.trans (E.right p.2)
  ψ p x := E.ψ p.2 x * d.transition (E.l p.2) (D.r p.1) x * D.ψ p.1 x
  cont p := (((E.cont p.2).mono inter_subset_right).mul
      ((d.continuousOn_transition _ _).mono fun _ hx ↦ ⟨E.left _ hx.2,D.right _ hx.1⟩)).mul
    ((D.cont p.1).mono inter_subset_left)

theorem compatible_compose (hD : D.Compatible) (hE : E.Compatible) :
    (D.compose E).Compatible := by
  rintro ⟨a,i⟩ ⟨b,j⟩ x ⟨ha,hi⟩ ⟨hb,hj⟩
  dsimp [compose]
  rw [← hE i j x hi hj]
  have h : d.transition (E.l i) (E.l j) x =
      d.transition (E.l i) (D.r a) x * d.transition (D.r a) (D.r b) x *
        (d.transition (E.l j) (D.r b) x)⁻¹ := by
    rw [d.cocycle _ _ _ x (E.left i hi) (D.right a ha) (D.right b hb),
      ← d.transition_inverse _ _ (E.left j hj) (D.right b hb),
      d.cocycle _ _ _ x (E.left i hi) (D.right b hb) (E.left j hj)]
  rw [h,← hD a b x ha hb]
  group

end Change

theorem GaugeRelated.symm (h : GaugeRelated c d) : GaugeRelated d c := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D.reverse,D.compatible_reverse hD⟩

theorem GaugeRelated.trans (h : GaugeRelated c d) (k : GaugeRelated d e) :
    GaugeRelated c e := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨E,hE⟩ := k
  exact gauge_of_change (D.compose E) (D.compatible_compose E hD hE)

end ANNS.CousinData
