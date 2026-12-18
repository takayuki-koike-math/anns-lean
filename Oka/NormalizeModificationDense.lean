module

public import Oka.NormalizeModification

/-! Modifications preserve density under inverse image. Descent holds on a dense open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable (h : IsModification u)

namespace IsModification

include h

/-- No analyticity condition on the dense set is needed. -/
theorem dense_preimage {E : Set X} (t : Dense E) : Dense (j ⁻¹' E) := by
  obtain ⟨U,d,e⟩ := h.generic
  have k := (t.preimage U.isOpen.isOpenMap_subtypeVal).preimage e.emb.isOpenMap
  intro y
  rw [mem_closure_iff]
  intro S o i
  obtain ⟨z,hz,l⟩ := d.inter_open_nonempty S o ⟨y,i⟩
  obtain ⟨w,hw,m⟩ := k.inter_open_nonempty (Subtype.val ⁻¹' S)
    (o.preimage continuous_subtypeVal) ⟨⟨z,l⟩,hz⟩
  exact ⟨w.val,hw,m⟩

theorem dense_descent : Dense (descentFailure u)ᶜ := by
  obtain ⟨U,d,e⟩ := h.generic
  intro x
  obtain ⟨y,rfl⟩ := h.onto x
  apply mem_closure_iff.mpr
  intro S o i
  obtain ⟨z,hz,l⟩ := d.inter_open_nonempty _ (o.preimage h.proper.continuous) ⟨y,i⟩
  exact ⟨j z,hz,fun n => n (chart_descends u h.onto e l)⟩

theorem dense_normal_part : Dense (normalPart A j) :=
  h.dense_preimage (dense_normal h.target)

theorem dense_regular_part : Dense (j ⁻¹' reg A) :=
  h.dense_preimage (dense_reg h.target)

end IsModification
end Oka.Grauert.Normalize
