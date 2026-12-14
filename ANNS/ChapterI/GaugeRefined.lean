module

public import ANNS.ChapterI.CousinGauge
public import ANNS.ChapterI.BundleAtlas

/-! # I.7.26 — local changes on arbitrary common refinements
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

/-- Two refinement maps and local changes of fiber coordinates. -/
structure Change (c : Cocycle ι X G) (d : Cocycle κ X G) (α : Type*) where
  W : α → Set X
  opened : ∀ a, IsOpen (W a)
  cover : ∀ x, ∃ a, x ∈ W a
  l : α → ι
  r : α → κ
  left : ∀ a, W a ⊆ c.U (l a)
  right : ∀ a, W a ⊆ d.U (r a)
  ψ : α → X → G
  cont : ∀ a, ContinuousOn (ψ a) (W a)

namespace Change

variable (D : Change c d α)

def source : c.Refinement α := ⟨D.W,D.opened,D.cover,D.l,D.left⟩
def target : d.Refinement α := ⟨D.W,D.opened,D.cover,D.r,D.right⟩

/-- Exactly the equality of Mini-Exercise I.7.26, only on double overlaps. -/
def Compatible : Prop :=
  ∀ a b x, x ∈ D.W a → x ∈ D.W b →
    D.ψ a x * c.transition (D.l a) (D.l b) x * (D.ψ b x)⁻¹ =
      d.transition (D.r a) (D.r b) x

theorem compatible_iff : D.Compatible ↔
    ∀ a b x, x ∈ D.W a → x ∈ D.W b →
      D.ψ a x * c.transition (D.l a) (D.l b) x =
        d.transition (D.r a) (D.r b) x * D.ψ b x := by
  unfold Compatible
  simp only [mul_inv_eq_iff_eq_mul]

def pointCover : Change c d X where
  W x := D.W (D.cover x).choose
  opened _ := D.opened _
  cover x := ⟨x,(D.cover x).choose_spec⟩
  l x := D.l (D.cover x).choose
  r x := D.r (D.cover x).choose
  left _ := D.left _
  right _ := D.right _
  ψ x := D.ψ (D.cover x).choose
  cont _ := D.cont _

theorem compatible_pointCover (h : D.Compatible) : D.pointCover.Compatible :=
  fun _ _ _ ha hb ↦ h _ _ _ ha hb

end Change

/-- It suffices to quantify over covers indexed by X, even when the original
covers have different index universes. See `gauge_of_change`. -/
def GaugeRelated (c : Cocycle ι X G) (d : Cocycle κ X G) : Prop :=
  ∃ D : Change c d X, D.Compatible

theorem gauge_of_change (D : Change c d α) (h : D.Compatible) : GaugeRelated c d :=
  ⟨D.pointCover,D.compatible_pointCover h⟩

theorem gauge_refl (c : Cocycle ι X G) : GaugeRelated c c := by
  let D : Change c c ι := ⟨c.U,c.isOpen_U,c.cover,id,id,fun _ ↦ Subset.rfl,
    fun _ ↦ Subset.rfl,fun _ _ ↦ 1,fun _ ↦ continuousOn_const⟩
  apply gauge_of_change D
  intro a b x _ _
  simp [D]

end ANNS.CousinData
