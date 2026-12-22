module

public import Oka.AnalyticAtlas

/-! # ANNS IV.2.14. A compact preimage of a small closed polydisc -/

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

def block (u : U → (Fin d → ℂ)) (z : Fin d → ℂ) (r : ℝ) : Set X :=
  Subtype.val '' (u ⁻¹' closedBall z r)

theorem closed_smaller (h : Continuous u) (k : IsCompact (u ⁻¹' closedBall z t)) (i : s ≤ t) :
    IsCompact (u ⁻¹' closedBall z s) :=
  k.of_isClosed_subset (isClosed_closedBall.preimage h)
    (preimage_mono (closedBall_subset_closedBall i))

theorem radius [LocallyCompactSpace X] (e : IsEmbedding u) (w : p.val ∈ W) :
    ∃ t : ℝ, 0 < t ∧ IsCompact (u ⁻¹' closedBall (u p) t) ∧
      block u (u p) t ⊆ (W : Set X) := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨K,c,k,b⟩ := exists_compact_subset
    (W.isOpen.preimage (continuous_subtypeVal (p := (· ∈ U)))) (show p.val ∈ W from w)
  have a : ∀ᶠ z in 𝓝 (u p), ∀ y, u y = z → y ∈ K := by
    rw [← eventually_comap,← e.isInducing.nhds_eq_comap]
    exact mem_interior_iff_mem_nhds.mp k
  obtain ⟨t,l,j⟩ := Metric.nhds_basis_closedBall.mem_iff.mp a
  have m : u ⁻¹' closedBall (u p) t ⊆ K := fun y v => j v y rfl
  refine ⟨t,l,c.of_isClosed_subset (isClosed_closedBall.preimage e.continuous) m,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact b (m hy)

theorem in_interior (c : Continuous u) (h : 0 < r) (p : U) :
    p.val ∈ interior (block u (u p) r) := by
  apply mem_interior_iff_mem_nhds.mpr
  have m : u ⁻¹' closedBall (u p) r ∈ 𝓝 p :=
    c.continuousAt (closedBall_mem_nhds _ h)
  exact U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds m

theorem bigger (c : Continuous u) (k : IsCompact (u ⁻¹' closedBall z t))
    (a : r < t) (v : block u z r ⊆ (V : Set X)) :
    ∃ s : ℝ, r < s ∧ s < t ∧ ∀ y : U, u y ∈ ball z s → y.val ∈ V := by
  let M : Set U := u ⁻¹' closedBall z t ∩ Subtype.val ⁻¹' ((V : Set X)ᶜ)
  have m : IsCompact M := k.inter_right (V.isOpen.isClosed_compl.preimage continuous_subtypeVal)
  rcases M.eq_empty_or_nonempty with e|e
  · obtain ⟨s,i,l⟩ := exists_between a
    refine ⟨s,i,l,fun y hy => ?_⟩
    by_contra w
    exact notMem_empty y (e ▸ (show y ∈ M from ⟨closedBall_subset_closedBall l.le
      (ball_subset_closedBall hy),w⟩) : y ∈ ∅)
  obtain ⟨x,hx,f⟩ := m.exists_isMinOn e (c.dist (continuous_const (y := z))).continuousOn
  have b : r < dist (u x) z := lt_of_not_ge fun l =>
    hx.2 (v ⟨x,mem_closedBall.mpr l,rfl⟩)
  obtain ⟨s,i,j⟩ := exists_between b
  have l := j.trans_le (mem_closedBall.mp hx.1)
  refine ⟨s,i,l,fun y hy => ?_⟩
  by_contra w
  have p : y ∈ M := ⟨closedBall_subset_closedBall l.le (ball_subset_closedBall hy),w⟩
  exact (mem_ball.mp hy).not_ge (j.le.trans (f p))

end Poly

end ANNS.ChapterIV.SteinLimit
