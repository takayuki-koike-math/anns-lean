module

public import ANNSUeda.Suspension.AnnularOverlap

/-! # ANNS IV.7. Biholomorphic product charts on the annular presentation. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

variable {D U : Set ℂ}

/-- The product chart of either A or B, with its indicated open fibre. -/
def annChart (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source) :
    OpenPartialHomeomorph S.Surface (ℂ × ℂ) := by
  have hsub : D ×ˢ U ⊆ D ×ˢ S.f.source := fun _ hp => ⟨hp.1,hs hp.2⟩
  have hop := h.opened.prod ho
  have hc : ContinuousOn S.annPoint (D ×ˢ U) :=
    fun _ hp => (S.ann_hol h (hsub hp)).continuousAt.continuousWithinAt
  have hm : IsOpenMap ((D ×ˢ U).domRestrict S.annPoint) := by
    intro V hv
    change IsOpen ((S.annPoint ∘ Subtype.val) '' V)
    rw [image_comp]
    exact S.ann_open h (by rintro _ ⟨v,_,rfl⟩; exact hsub v.property)
      (hop.isOpenMap_subtypeVal _ hv)
  exact (OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((S.injective_ann h).mono hsub).toPartialEquiv hc hm hop).symm

theorem annChart_inv (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source) :
    ⇑(S.annChart h ho hs).symm = S.annPoint := rfl

theorem annChart_target (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source) :
    (S.annChart h ho hs).target = D ×ˢ U := rfl

theorem annChart_source (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source) :
    (S.annChart h ho hs).source = S.annPoint '' (D ×ˢ U) := rfl

theorem annChart_hol (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (S.annChart h ho hs)
      (S.annChart h ho hs).source := by
  intro x hx
  let c := S.annChart h ho hs
  let p := c x
  have hp : p ∈ D ×ˢ U := c.map_source hx
  let q := (S.sheet p.1,p.2)
  have hm : q ∈ S.window := ⟨h.inside _ hp.1,hs hp.2⟩
  have he : S.point q = x := c.left_inv hx
  have hx' : x ∈ (S.chart q.1).source := by
    exact (show S.point q ∈ (S.chart q.1).source from (S.chart q.1).map_target (S.box_self hm))
      |> (fun t => Eq.mp (congrArg (fun y => y ∈ (S.chart q.1).source) he) t)
  have hq : S.chart q.1 x = q := (congrArg (S.chart q.1) he.symm).trans
    (S.chart_point (S.box_self hm))
  have hv : S.toAnn (S.chart q.1 x) ∈ D ×ˢ U := by
    rw [hq]
    change S.toAnn (S.sheet p.1,p.2) ∈ _
    rw [S.to_ann_sheet (h.nonzero _ hp.1)]
    exact hp
  have hu := contMDiffAt_of_mem_maximalAtlas (S.chart_maximal q.1) hx'
  have hh := S.toAnn_smooth.contMDiff.contMDiffAt.comp x hu
  apply ContMDiffAt.contMDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [(S.chart q.1).open_source.mem_nhds hx',
    hh.continuousAt ((h.opened.prod ho).mem_nhds hv)] with y hy hy'
  have hv' : c.symm (S.toAnn (S.chart q.1 y)) = y :=
    (S.ann_point (S.chart_window hy)).trans (S.point_chart hy)
  exact (congrArg c hv'.symm).trans (c.right_inv hy')

end Data

end
end ANNS.ChapterIV.Suspension
