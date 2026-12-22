module

public import ANNSUedaBridge.AffineNorm
public import ANNS.ChapterIII.FiberCompactCover

/-! # ANNS V.4.10. Compact sublevels and uniform comparisons in a finite shrinking. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open FiberExpansion.Overlap
abbrev Panels (D : Bundle A B J) := Shrink (X := TopCat.of X) D.U

theorem Bundle.panels [T2Space X] [CompactSpace X] (D : Bundle A B J) : Nonempty (Panels D) :=
  shrink (X := TopCat.of X) D.cover

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

variable (S : Panels D)

theorem bounded [CompactSpace X] :
    ∃ C : ℝ, 0 < C ∧ ∀ i : S.Index, ∀ t ∈ closure (S.patch i : Set X),
      ‖p.h (S.tag i) t‖ ≤ C := by
  let := S.finite
  have hc (i : S.Index) : IsCompact
      ((fun t => ‖p.h (S.tag i) t‖) '' closure (S.patch i : Set X)) :=
    isClosed_closure.isCompact.image_of_continuousOn (fun _ ht =>
      (p.prim.1 _ _ (S.small i ht)).continuousAt.norm.continuousWithinAt)
  obtain ⟨C,hC⟩ := (isCompact_iUnion hc).bddAbove
  exact ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun i t ht =>
    (hC (mem_iUnion.mpr ⟨i,mem_image_of_mem _ ht⟩)).trans (le_max_right _ _)⟩

theorem chart_compact {K : Set X} (hk : IsCompact K) (hi : K ⊆ D.U i)
    (r : ℝ) : IsCompact ((D.chart i).symm '' (K ×ˢ Metric.closedBall (0 : ℂ) r)) :=
  (hk.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((D.chart i).continuousOn_symm.mono (fun z hz => D.member (hi hz.1) z.2))

theorem compact [CompactSpace X] [T2Space X] (r : ℝ) :
    IsCompact {y | p.ψ y ≤ r} := by
  obtain ⟨T⟩ := D.panels
  let := T.finite
  obtain ⟨C,_,hc⟩ := p.bounded T
  have ht := isCompact_iUnion (fun j : T.Index =>
    chart_compact (D := D) (K := closure (T.patch j : Set X)) isClosed_closure.isCompact
      (T.small j) (r+C))
  apply ht.of_isClosed_subset (isClosed_le p.continuous continuous_const)
  intro y hy
  obtain ⟨j,hj⟩ := T.member (D.π y)
  have hm := subset_closure (s := (T.patch j : Set X)) hj
  have hi := T.small j hm
  refine mem_iUnion.mpr ⟨j,⟨(D.π y,D.w (T.tag j) y),⟨hm,?_⟩,D.recover hi⟩⟩
  change p.ψ y ≤ r at hy
  rw [Metric.mem_closedBall,dist_zero_right]
  rw [p.local_value hi] at hy
  have e : D.w (T.tag j) y = p.q (T.tag j) y - p.h (T.tag j) (D.π y) :=
    (add_sub_cancel_right _ _).symm
  exact (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add hy (hc j _ hm)))

theorem compact_level [CompactSpace X] [T2Space X] (r : ℝ) :
    IsCompact {y | p.ψ y = r} :=
  (p.compact r).of_isClosed_subset (isClosed_eq p.continuous continuous_const)
    (fun _ h => le_of_eq h)

theorem compact_band [CompactSpace X] [T2Space X] (r s : ℝ) :
    IsCompact {y | r ≤ p.ψ y ∧ p.ψ y ≤ s} :=
  (p.compact s).of_isClosed_subset
    ((isClosed_le continuous_const p.continuous).inter (isClosed_le p.continuous continuous_const))
    (fun _ h => h.2)

end Gauge

end
end ANNS.ChapterV.Affine
