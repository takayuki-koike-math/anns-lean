module

public import ANNS.ChapterIII.PrimitiveInverse

/-! # ANNS III.2.178. A uniform radius for normalized inverse branches on a compact curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

structure System (e : (Tangent.canonical b).data.Frame ⊤) where
  r : ℝ
  pos : 0 < r
  u : X → Primitive e
  center : ∀ x,x ∈ (u x).c.source
  lifts : ∀ x,ball ((u x).c x) r ⊆ (u x).c.target

theorem smaller (x : X) :
    ∃ (u : Primitive e) (W : Opens X) (r : ℝ),x ∈ W ∧ 0 < r ∧
      ∀ y ∈ W,y ∈ u.c.source ∧ ball (u.c y) r ⊆ u.c.target := by
  obtain ⟨u,hx⟩ := primitive_exists e x
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (u.c.open_target.mem_nhds (u.c.map_source hx))
  let W := u.c.source ∩ u.c ⁻¹' ball (u.c x) (r/2)
  have ho : IsOpen W :=
    u.c.continuousOn.isOpen_inter_preimage u.c.open_source isOpen_ball
  have hp : 0 < r/2 := by positivity
  refine ⟨u,⟨W,ho⟩,r/2,⟨hx,mem_ball_self hp⟩,hp,fun y hy => ⟨hy.1,?_⟩⟩
  intro z hz
  apply h
  rw [mem_ball]
  have h₁ := mem_ball.mp hz
  have h₂ : dist (u.c y) (u.c x) < r/2 := hy.2
  exact (dist_triangle _ (u.c y) _).trans_lt (by linarith)

theorem uniform [CompactSpace X] : Nonempty (System e) := by
  choose u W r hw hr h using smaller e
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (W i : Set X))
    (fun i => (W i).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ i : s,t < r i :=
    Filter.eventually_all.mpr (fun i =>
      (gt_mem_nhds (hr i) : ∀ᶠ t in 𝓝 (0:ℝ),t < r i).filter_mono nhdsWithin_le_nhds)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs'⟩ := (hp.and hl).exists
  have hW (x : X) : ∃ i : s,x ∈ W i := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  choose a ha using hW
  exact ⟨⟨t,ht,fun x => u (a x),fun x => (h _ x (ha x)).1,
    fun x => (ball_subset_ball (hs' (a x)).le).trans (h _ x (ha x)).2⟩⟩

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
