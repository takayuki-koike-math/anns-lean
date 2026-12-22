module

public import ANNS.ChapterIII.UniformTwoSheets

/-! # ANNS III.2.176. Shrinking the two sheets away from the pole. -/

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

theorem Sheet.shrink (B : Sheet b₁ p F) (hz : z ∈ F '' B.s) :
    ∃ (S : Sheet b₁ p F) (K : Set X),IsCompact K ∧ S.s ⊆ K ∧ K ⊆ B.s ∧ z ∈ F '' S.s := by
  obtain ⟨x,hx,rfl⟩ := hz
  let e := chart b₁ B.base
  have ht : e '' B.s ⊆ e.target := (e.mapsTo.mono_left B.subset).image_subset
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_image_of_subset_source B.isOpen B.subset).mem_nhds (mem_image_of_mem e hx))
  have hu := hsub.trans ht
  have hk : e.symm '' closedBall (e x) r ⊆ B.s :=
    (image_mono hsub).trans (e.symm_image_image_of_subset_source B.subset).subset
  have hl : e.symm '' ball (e x) r ⊆ B.s := (image_mono ball_subset_closedBall).trans hk
  exact ⟨⟨B.base,_,hl.trans B.subset,e.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hu),fun h => B.finite (hl h),B.injective.mono hl⟩,_,
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hu),
    image_mono ball_subset_closedBall,hk,_,⟨_,mem_ball_self hr,e.left_inv (B.subset hx)⟩,rfl⟩

include P in
theorem twins [T2Space X] [PreconnectedSpace X] (b₁ : A.Pure 1)
    (hi : ¬InjOn F {p}ᶜ) :
    ∃ (S T : Sheet b₁ p F) (K : Set X) (z : ℂ) (r : ℝ), 0 < r ∧ Disjoint S.s T.s ∧
      closedBall z r ⊆ F '' S.s ∩ F '' T.s ∧ IsCompact K ∧ p ∉ K ∧ S.s ⊆ K ∧ T.s ⊆ K := by
  obtain ⟨B,C,z,s,hs,hdis,hsub⟩ := P.two_sheets b₁ hi
  obtain ⟨hz,hz'⟩ := hsub (mem_closedBall_self hs.le)
  obtain ⟨S,K,hK,hS,hk,hm⟩ := B.shrink hz
  obtain ⟨T,L,hL,hT,hl,hn⟩ := C.shrink hz'
  obtain ⟨r,hr,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((P.opens b₁ S.isOpen S.finite).inter (P.opens b₁ T.isOpen T.finite)).mem_nhds ⟨hm,hn⟩)
  exact ⟨S,T,K ∪ L,z,r,hr,hdis.mono (hS.trans hk) (hT.trans hl),hU,hK.union hL,
    fun h => h.elim (fun a => B.finite (hk a)) (fun a => C.finite (hl a)),
    hS.trans subset_union_left,hT.trans subset_union_right⟩

end Pole

end ANNS.ChapterIII.Uniformization
