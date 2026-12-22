module

public import ANNS.ChapterIII.UniformTwins

/-! # ANNS III.2.176. The exterior sheet of a simple pole and its finite rim. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

namespace Pole

variable {p : X} {b₁ : A.Pure 1} (P : Pole A p F)

/-- One ordinary sheet containing exactly the inverse images in a chosen punctured
neighborhood of the pole. Other sheets need not have bounded image. -/
structure Exterior (b₁ : A.Pure 1) (p : X) (F : X → ℂ) where
  B : Sheet b₁ p F
  L : Set X
  compact : IsCompact L
  subset : B.s ⊆ L
  nhds : ∀ᶠ x in 𝓝 p,x ≠ p → x ∈ B.s
  R : ℝ
  outside : ∀ x ∈ B.s,R < ‖F x‖
  cover : {z : ℂ | R < ‖z‖} ⊆ F '' B.s
  rim : ∀ x ∈ L,x ≠ p → x ∉ B.s → ‖F x‖ = R

include P

theorem near (M : ℝ) :
    ∀ᶠ x in 𝓝 p,x ≠ p → M < ‖F x‖ := by
  let N := |M|+1
  have hN : 0 < N := by unfold N; positivity
  have hn : M < N := (le_abs_self M).trans_lt (lt_add_one _)
  have ht : ball (0:ℂ) N⁻¹ ∈ 𝓝 (P.t p) := by
    rw [P.center]
    exact ball_mem_nhds _ (inv_pos.mpr hN)
  filter_upwards [P.t.open_source.mem_nhds P.mem,(P.t.continuousAt P.mem) ht] with x hx hm h
  rw [P.reciprocal _ hx h,norm_inv]
  exact hn.trans ((lt_inv_comm₀ hN (norm_pos_iff.mpr (P.nonzero hx h))).mpr
    (by simpa [mem_ball] using (show P.t x ∈ ball (0:ℂ) N⁻¹ from hm)))

theorem exterior [T2Space X] (b₁ : A.Pure 1) {K : Set X} (hk : IsCompact K)
    (hp : p ∉ K) (M : ℝ) :
    ∃ E : Exterior b₁ p F,Disjoint E.L K ∧ M < E.R := by
  let N := |M|+1
  have hn : 0 < N := by unfold N; positivity
  let t := P.t
  let c := chart b₁ p
  have ht : 𝓝 (0:ℂ) ≤ 𝓝 (t p) := by rw [show t p = 0 from P.center]
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (t.open_target.mem_nhds P.zero_mem)
      (ht (t.tendsto_symm P.mem (inter_mem (c.open_source.mem_nhds (TranslationCurve.center b₁ p))
        (hk.isClosed.isOpen_compl.mem_nhds hp))))) (ball_mem_nhds 0 (inv_pos.mpr hn)))
  have hu : closedBall (0:ℂ) r ⊆ t.target := fun _ h => (hsub h).1.1
  let L := t.symm '' closedBall (0:ℂ) r
  have hl : L ⊆ c.source ∩ Kᶜ := image_subset_iff.mpr (fun _ h => (hsub h).1.2)
  let S := (t.source ∩ t ⁻¹' ball 0 r) \ {p}
  have hs : S ⊆ L := fun _ h =>
    ⟨_,ball_subset_closedBall h.1.2,t.left_inv h.1.1⟩
  have ho : IsOpen S :=
    (t.isOpen_inter_preimage isOpen_ball).sdiff isClosed_singleton
  have hi : InjOn F S := by
    intro x hx y hy he
    rw [P.reciprocal _ hx.1.1 hx.2,P.reciprocal _ hy.1.1 hy.2] at he
    exact t.injOn hx.1.1 hy.1.1 (inv_injective he)
  have hv : ∀ᶠ x in 𝓝 p,x ≠ p → x ∈ S := by
    have hw : t p ∈ ball 0 r := P.center.symm ▸ mem_ball_self hr
    filter_upwards [(t.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨P.mem,hw⟩] with x hx h
    exact ⟨hx,h⟩
  have hout (x : X) (hx : x ∈ S) : r⁻¹ < ‖F x‖ := by
    rw [P.reciprocal _ hx.1.1 hx.2,norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.mpr (P.nonzero hx.1.1 hx.2))).mpr
      (by simpa [mem_ball] using (show t x ∈ ball 0 r from hx.1.2))
  have him : {z : ℂ | r⁻¹ < ‖z‖} ⊆ F '' S := by
    intro z hz
    obtain ⟨_,h,hf⟩ := P.large_preimage hr hu hz
    have hw : z⁻¹ ∈ ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right,norm_inv]
      exact (inv_lt_comm₀ ((inv_pos.mpr hr).trans hz) hr).mpr hz
    have hm := hu (ball_subset_closedBall hw)
    exact ⟨_,⟨⟨t.map_target hm,show t (t.symm z⁻¹) ∈ ball 0 r by rwa [t.right_inv hm]⟩,h⟩,hf⟩
  have hb (x : X) (hx : x ∈ L) (h : x ≠ p) (he : x ∉ S) : ‖F x‖ = r⁻¹ := by
    obtain ⟨z,hz,rfl⟩ := hx
    have hm := t.map_target (hu hz)
    have hu' : z ∉ ball (0:ℂ) r := fun hw => he ⟨⟨hm,show t (t.symm z) ∈ ball 0 r by
      rwa [t.right_inv (hu hz)]⟩,h⟩
    rw [P.reciprocal _ hm h,t.right_inv (hu hz),norm_inv]
    exact congrArg Inv.inv (le_antisymm (by simpa using hz) (by simpa [mem_ball] using hu'))
  have hle : r ≤ N⁻¹ := by
    have hnr : (r:ℂ) ∈ closedBall (0:ℂ) r := by simp [abs_of_pos hr]
    simpa [mem_ball,abs_of_pos hr] using (mem_closedBall.mp (ball_subset_closedBall (hsub hnr).2))
  exact ⟨⟨⟨p,S,hs.trans (hl.trans inter_subset_left),ho,fun h => h.2 rfl,hi⟩,L,
    (isCompact_closedBall _ _).image_of_continuousOn (t.continuousOn_symm.mono hu),
    hs,hv,r⁻¹,hout,him,hb⟩,disjoint_left.mpr (fun _ h => (hl h).2),
    ((le_abs_self M).trans_lt (lt_add_one _)).trans_le ((le_inv_comm₀ hn hr).mpr hle)⟩

end Pole

end ANNS.ChapterIII.Uniformization
