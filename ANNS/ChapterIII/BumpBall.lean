module

public import ANNS.ChapterIII.BumpCoordinates

/-! # ANNS III.2.158. Stein slices of coordinate balls -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

/-- A coordinate ball with the closed ball still inside the chart. -/
structure Region (A : Functions X) where
  a : Coordinate A
  c : H a.dim
  r : ℝ
  pos : 0 < r
  inside : closedBall c r ⊆ a.e.target

namespace Region
variable (b : Region A)

abbrev dom : Opens X :=
  ⟨b.a.e.source ∩ b.a.e ⁻¹' ball b.c b.r,b.a.e.isOpen_inter_preimage isOpen_ball⟩

abbrev outer : Set X := b.a.e.symm '' closedBall b.c b.r

abbrev j (x : b.dom) := b.a.e x.val

theorem pres : Presentation (onOpen A b.dom) b.j :=
  (chart_of_le A (show b.dom ≤ b.a.source from fun _ h => h.1)).presentation b.a.pres

theorem compact : IsCompact b.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn (b.a.e.continuousOn_symm.mono b.inside)

theorem subset : (b.dom : Set X) ⊆ b.outer := fun x hx =>
  ⟨b.a.e x,ball_subset_closedBall hx.2,b.a.e.left_inv hx.1⟩

theorem preimage (t : ℝ) (ht : t < b.r) :
    IsCompact (b.j ⁻¹' closedBall b.c t) := by
  rw [b.pres.embedding.isCompact_iff,image_preimage_eq_of_subset]
  · exact isCompact_closedBall _ _
  intro z hz
  have y := b.inside (closedBall_subset_closedBall ht.le hz)
  have k : b.a.e.symm z ∈ b.dom :=
    ⟨b.a.e.map_target y,show b.a.e (b.a.e.symm z) ∈ ball b.c b.r by
      rw [b.a.e.right_inv y]; exact closedBall_subset_ball ht hz⟩
  exact ⟨⟨_,k⟩,b.a.e.right_inv y⟩

theorem stein : SteinOpen A b.dom :=
  ball_stein b.pres b.c b.pos (fun y => y.property.2) b.preimage

abbrev pull (v : X → ℝ) := v ∘ b.a.e.symm

def Good (v : X → ℝ) (B : Hess b.a.dim) : Prop :=
  PositiveOn B (b.pull v) (closedBall b.c b.r)

theorem slice {B : Hess b.a.dim} (h : b.Good v B) (t : ℝ)
    (e : ∀ x ∈ b.dom, x ∈ U ↔ v x < t) : SteinOpen A (b.dom ⊓ U) := by
  have l : PositiveOn B (b.pull v) (ball b.c b.r) :=
    PositiveOn.mono h ball_subset_closedBall
  have r := l.supports isOpen_ball (convex_ball b.c b.r)
  apply r.slice b.pres b.stein (fun y => y.property.2)
    (fun _ hy => (l _ hy).1.continuousAt.continuousWithinAt) inf_le_left
  intro y
  change (y.val ∈ b.dom ∧ y.val ∈ U) ↔ v (b.a.e.symm (b.a.e y.val)) < t
  rw [b.a.e.left_inv y.property.1,and_iff_right y.property,e _ y.property]

end Region

end ANNS.ChapterIII.Bumping.Support
