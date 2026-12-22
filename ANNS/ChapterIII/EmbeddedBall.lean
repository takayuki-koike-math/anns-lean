module

public import ANNS.ChapterIII.EmbeddedExtension
public import ANNS.ChapterIII.PshClosedWindow

/-! # ANNS III.2.157. Relatively compact Stein slices in local embeddings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open scoped Manifold
variable {K L : Set X} {q : X} {a : Patch A p} {r t c d : ℝ}
variable {w : X → ℝ}

/-- Local closedness of the chart suffices for properness over a small
    closed ball. Points in the ambient ball need not belong to the image. -/
structure Ball (A : Functions X) where
  p : X
  a : Patch A p
  r : ℝ
  pos : 0 < r
  closed : ∃ Z : Set (H a.dim), IsClosed Z ∧
    ∀ z ∈ closedBall (a.j p) r, z ∈ a.range ↔ z ∈ Z

namespace Ball
variable (b : Ball A)

abbrev center := b.a.j b.p

abbrev dom : Opens X :=
  ⟨b.a.base ∩ b.a.j ⁻¹' ball b.center b.r,
    b.a.on_base.isOpen_inter_preimage b.a.base.isOpen isOpen_ball⟩

abbrev outer := (b.a.base : Set X) ∩ b.a.j ⁻¹' closedBall b.center b.r
abbrev j (y : b.dom) := b.a.j y.val

theorem pres : Presentation (onOpen A b.dom) b.j :=
  (chart_of_le A (show b.dom ≤ b.a.base from fun _ h => h.1)).presentation b.a.pres

theorem subset : (b.dom : Set X) ⊆ b.outer :=
  fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩

theorem compact_part (t : ℝ) (i : t ≤ b.r) :
    IsCompact ((b.a.base : Set X) ∩ b.a.j ⁻¹' closedBall b.center t) := by
  obtain ⟨Z,c,h⟩ := b.closed
  let j := fun x : b.a.base => b.a.j x.val
  have k : IsCompact (j ⁻¹' closedBall b.center t) := by
    rw [b.a.pres.embedding.isCompact_iff]
    have e : j '' (j ⁻¹' closedBall b.center t) = closedBall b.center t ∩ Z := by
      ext z
      rw [image_preimage_eq_inter_range]
      change (z ∈ closedBall b.center t ∧ z ∈ range j) ↔ z ∈ closedBall b.center t ∧ z ∈ Z
      refine and_congr_right fun m => ?_
      rw [← h z (closedBall_subset_closedBall i m)]
      exact (b.a.range_eq ▸ Iff.rfl)
    rw [e]
    exact (isCompact_closedBall _ _).inter_right c
  have e : Subtype.val '' (j ⁻¹' closedBall b.center t) =
      (b.a.base : Set X) ∩ b.a.j ⁻¹' closedBall b.center t := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  rw [← e]
  exact k.image continuous_subtypeVal

theorem compact : IsCompact b.outer := b.compact_part _ le_rfl

theorem preimage (t : ℝ) (i : t < b.r) : IsCompact (b.j ⁻¹' closedBall b.center t) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have e : Subtype.val '' (b.j ⁻¹' closedBall b.center t) =
      (b.a.base : Set X) ∩ b.a.j ⁻¹' closedBall b.center t := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property.1,hz⟩
    exact fun h => ⟨⟨x,h.1,closedBall_subset_ball i h.2⟩,h.2,rfl⟩
  rw [e]
  exact b.compact_part _ i.le

theorem stein : SteinOpen A b.dom :=
  ball_stein b.pres b.center b.pos (fun y => y.property.2) b.preimage

end Ball

end ANNS.ChapterIII.Bumping.Support.Embedded
