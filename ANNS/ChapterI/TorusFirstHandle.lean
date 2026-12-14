module

public import ANNS.ChapterI.TorusHandleGluing

/-! # I.8.11. The first saddle and the two ends of its handle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

instance circleCompact : CompactSpace circle := turnHomeo.symm.compactSpace

abbrev Box := Edge × Edge

def half := piece 0 (by norm_num) (by norm_num)

theorem half_range (x : circle) : x ∈ range half ↔ x.val.2 ≤ 0 :=
  piece_range _ _ x

theorem rev_piece_range {a : ℝ} (lo : -1 < a) (hi : a < 1) (x : circle) :
    x ∈ range (rev ∘ piece a lo hi) ↔ -a ≤ x.val.2 := by
  have he : x ∈ range (rev ∘ piece a lo hi) ↔ rev x ∈ range (piece a lo hi) := by
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨u,(rev_rev _).symm⟩
    · rintro ⟨u,hu⟩; exact ⟨u,(congrArg rev hu).trans (rev_rev _)⟩
  rw [he,piece_range]
  change -x.val.2 ≤ a ↔ _
  constructor <;> intro h <;> linarith

def bottom : Box → Pairs := Prod.map half (rev ∘ half)
def saddle₁ : Box → Pairs := Prod.map half half

theorem bottom_range (x : Pairs) :
    x ∈ range bottom ↔ x.1.val.2 ≤ 0 ∧ 0 ≤ x.2.val.2 := by
  rw [bottom,range_prodMap,mem_prod,half_range,half,rev_piece_range,neg_zero]

theorem saddle₁_range (x : Pairs) :
    x ∈ range saddle₁ ↔ x.1.val.2 ≤ 0 ∧ x.2.val.2 ≤ 0 := by
  rw [saddle₁,range_prodMap,mem_prod,half_range,half_range]

theorem half_embedding : IsEmbedding half :=
  ((continuous_piece _ _).isClosedEmbedding (piece_injective _ _)).isEmbedding

theorem coords_mem {Y : Type*} (m : Y → Pairs) (x : Pairs) :
    coords x ∈ range (coords ∘ m) ↔ x ∈ range m := by
  rw [range_comp,coords_embedding.injective.mem_set_image]

/-- The zero sublevel is the first rectangle with a second rectangle
attached along precisely its two opposite ends. -/
theorem firstHandle :
    Gluing (closedLevel 0) (coords ∘ bottom) (coords ∘ saddle₁)
      (fun p ↦ ends p.2) (fun p ↦ ends p.2) where
  baseEmbedding := coords_embedding.comp (half_embedding.prodMap
    ((continuous_rev.isClosedEmbedding rev_injective).isEmbedding.comp half_embedding))
  handleEmbedding := coords_embedding.comp (half_embedding.prodMap half_embedding)
  cover := union_image bottom saddle₁ 0 fun p ↦ by
    rw [bottom_range,saddle₁_range,coords_height]
    have he : peak p.2 * p.1.val.2 ≤ 0 ↔ p.1.val.2 ≤ 0 := by
      have h : 0 < peak p.2 := by linarith [(peak_bounds p.2).1]
      constructor <;> intro hx <;> nlinarith
    rw [he]
    exact ⟨fun h ↦ h.elim And.left And.left,fun h ↦ (le_total 0 p.2.val.2).imp
      (And.intro h) (And.intro h)⟩
  boundary_mem p := by
    rw [comp_apply,coords_mem,saddle₁_range]
    intro h
    have he : -(half p.2).val.2 ≤ 0 := h.2
    exact (piece_end (a := 0) (by norm_num) (by norm_num) p.2).mp
      (le_antisymm (piece_le _ _ p.2) (neg_nonpos.mp he))
  attaching p := by
    rw [comp_apply,coords_mem,bottom_range]
    change (half p.1).val.2 ≤ 0 ∧ 0 ≤ (half p.2).val.2 ↔ _
    rw [← piece_end (a := 0) (by norm_num) (by norm_num)]
    exact ⟨fun h ↦ le_antisymm (piece_le _ _ _) h.2,
      fun h ↦ ⟨piece_le _ _ _,h.ge⟩⟩

theorem first_free_sides (p : Box) : (coords (saddle₁ p)).1 = 0 ↔ ends p.1 := by
  rw [coords_height,mul_eq_zero]
  exact or_iff_right (by linarith [(peak_bounds (saddle₁ p).2).1]) |>.trans
    (piece_end (a := 0) (by norm_num) (by norm_num) p.1)

end ANNS.TorusHeight.Attach
