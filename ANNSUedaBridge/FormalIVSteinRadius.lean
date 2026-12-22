module

public import ANNSUedaBridge.FormalIVCompactRadius

/-! # ANNS IV.2.14. An open Stein neighbourhood basis of a closed block in a fixed chart -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Filter Topology TopologicalSpace Metric
open Oka.Stein Oka.Grauert

namespace Poly
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {d : ℕ}
variable {u : U → (Fin d → ℂ)} {p : U} {z : Fin d → ℂ} {r s t : ℝ}

def innerOpen (b : Presentation (onOpen A U) u) (z : Fin d → ℂ) (s : ℝ) : Opens X :=
  Open.up U ⟨u ⁻¹' ball z s,isOpen_ball.preimage b.embedding.continuous⟩

theorem open_stein (b : Presentation (onOpen A U) u)
    (k : IsCompact (u ⁻¹' closedBall z t)) (h : 0 < s) (l : s ≤ t) :
    SteinOpen A (innerOpen b z s) := by
  let L : Opens U := ⟨u ⁻¹' ball z s,isOpen_ball.preimage b.embedding.continuous⟩
  let D := Open.up U L
  let i : D ≤ U := Open.up_le U
  let j : D → U := Set.inclusion i
  have a (y : D) : u (j y) ∈ ball z s := (Open.up_mem U (j y)).mp y.property
  apply ball_stein ((chart_of_le A i).presentation b) z h a
  intro v sv
  apply (IsEmbedding.inclusion i).isCompact_iff.mpr
  have e : j '' ((u ∘ j) ⁻¹' closedBall z v) = u ⁻¹' closedBall z v := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hy
      exact ⟨⟨y.val,(Open.up_mem U y).mpr (closedBall_subset_ball sv hy)⟩,hy,rfl⟩
  exact (congrArg IsCompact e).mpr (closed_smaller b.embedding.continuous k (sv.le.trans l))

theorem basis (b : Presentation (onOpen A U) u) (k : IsCompact (u ⁻¹' closedBall z t))
    (h : 0 < r) (a : r < t) (v : block u z r ⊆ (V : Set X)) :
    ∃ D : Opens X, block u z r ⊆ (D : Set X) ∧ D ≤ V ∧ SteinOpen A D := by
  obtain ⟨s,i,l,m⟩ := bigger b.embedding.continuous k a v
  refine ⟨innerOpen b z s,?_,?_,open_stein b k (h.trans i) l.le⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,closedBall_subset_ball i hy,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact m y hy

theorem small [LocallyCompactSpace X] (b : Presentation (onOpen A U) u) (w : p.val ∈ W) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (block u (u p) r) ∧
      p.val ∈ interior (block u (u p) r) ∧ block u (u p) r ⊆ (W : Set X) ∧
      ∀ V : Opens X, block u (u p) r ⊆ (V : Set X) →
        ∃ D : Opens X, block u (u p) r ⊆ (D : Set X) ∧ D ≤ V ∧ SteinOpen A D := by
  obtain ⟨t,l,k,v⟩ := radius b.embedding w
  obtain ⟨r,h,i⟩ := exists_between l
  refine ⟨r,h,(closed_smaller b.embedding.continuous k i.le).image continuous_subtypeVal,
    in_interior b.embedding.continuous h p,?_,fun _ => basis b k h i⟩
  exact Subset.trans (image_mono (preimage_mono (closedBall_subset_closedBall i.le))) v

end Poly

end ANNS.ChapterIV.SteinLimit
