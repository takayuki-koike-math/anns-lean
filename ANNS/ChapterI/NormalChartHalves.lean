module

public import ANNS.ChapterI.NormalCrossingSigns
public import ANNS.ChapterI.RegularHalfBall

/-! # I.8.56. A basis of split coordinate balls -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

open Metric

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem chart_halves (A : OpenPartialHomeomorph X (ℝ × F)) {x : X}
    (hx : x ∈ A.source) (h₀ : A x=0) (a : ℝ) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ A.source ∧ W ⊆ s ∧
      ∀ b, IsOpen (W ∩ {z | a*(A z).1 ∈ half b}) ∧
        IsPreconnected (W ∩ {z | a*(A z).1 ∈ half b}) := by
  obtain ⟨V,vs,vo,vx⟩ := mem_nhds_iff.mp hs
  have hm : (0 : ℝ × F) ∈ A.target ∩ A.symm ⁻¹' V := by
    rw [← h₀]
    exact ⟨A.map_source hx,by rw [mem_preimage,A.left_inv hx]; exact vx⟩
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (A.isOpen_inter_preimage_symm vo) 0 hm
  let W := A.source ∩ A ⁻¹' ball 0 r
  refine ⟨W,A.isOpen_inter_preimage isOpen_ball,⟨hx,by rw [mem_preimage,h₀];exact mem_ball_self hr⟩,
    inter_subset_left,?_,fun b ↦ ?_⟩
  · intro z hz
    have h : A.symm (A z) ∈ V := (hrV hz.2).2
    rw [A.left_inv hz.1] at h
    exact vs h
  let Q := ball (0 : ℝ × F) r ∩ {y | a*y.1 ∈ half b}
  have oq : IsOpen Q := isOpen_ball.inter ((half_open b).preimage
    (show Continuous (fun y : ℝ × F ↦ a*y.1) from continuous_const.mul continuous_fst))
  have hconv : Convex ℝ (half b) := by
    cases b
    · exact convex_Iio _
    · exact convex_Ioi _
  have hq : Convex ℝ Q := (convex_ball _ _).inter
    (hconv.linear_preimage (a • LinearMap.fst ℝ ℝ F))
  have he : W ∩ {z | a*(A z).1 ∈ half b}=A.source ∩ A ⁻¹' Q := by
    ext z
    exact and_assoc
  rw [he]
  refine ⟨A.isOpen_inter_preimage oq,?_⟩
  have hi : A.source ∩ A ⁻¹' Q=A.symm '' Q := by
    ext z
    constructor
    · intro hz
      exact ⟨A z,hz.2,A.left_inv hz.1⟩
    · rintro ⟨y,hy,rfl⟩
      have ht := (hrV hy.1).1
      exact ⟨A.map_target ht,by rw [mem_preimage,A.right_inv ht];exact hy⟩
  rw [hi]
  exact hq.isPreconnected.image _ (A.continuousOn_symm.mono fun _ hy ↦ (hrV hy.1).1)

end ANNS.Hypersurface
