module

public import ANNSUeda.Suspension.AnnularComponents

/-! # ANNS IV.7. The annular charts respect the given retraction and its horizontal plaques. -/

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

variable {D U : Set ℂ}

theorem annular_fiber (h : S.Thin D) (ho : IsOpen U) (hs : U ⊆ S.f.source)
    (hp : p ∈ D ×ˢ U) :
    ∀ᶠ y in 𝓝 (S.annPoint p),
      (S.annChart h ho hs y).2 = S.wcoord (S.sheet p.1) y := by
  let c := S.annChart h ho hs
  let q := (S.sheet p.1,p.2)
  let x := S.point q
  have hm : q ∈ S.window := ⟨h.inside _ hp.1,hs hp.2⟩
  have hx : x ∈ (S.chart q.1).source := (S.chart q.1).map_target (S.box_self hm)
  have hh : S.toAnn (S.chart q.1 x) ∈ D ×ˢ U := by
    rw [show S.chart q.1 x = q from S.chart_point (S.box_self hm)]
    exact (show S.toAnn q = p from S.to_ann_sheet (h.nonzero _ hp.1)) ▸ hp
  have hct := S.toAnn_smooth.continuous.continuousAt.comp ((S.chart q.1).continuousAt hx)
  filter_upwards [(S.chart q.1).open_source.mem_nhds hx,
    hct ((h.opened.prod ho).mem_nhds hh)] with y hy hy'
  have hv : c.symm (S.toAnn (S.chart q.1 y)) = y :=
    (S.ann_point (S.chart_window hy)).trans (S.point_chart hy)
  have hh' := (congrArg c hv.symm).trans (c.right_inv hy')
  have e := congrArg Prod.snd hh'
  exact e

theorem annular_horizontal {D : Set ℂ} (h : S.Thin D) (hw : w ∈ S.f.source)
    {T : Type} [TopologicalSpace T] {γ : T → ℂ}
    (hc : Continuous γ) (hd : ∀ t,γ t ∈ D) :
    S.Horizontal (fun t => S.annPoint (γ t,w)) := by
  let F := fun t => S.annPoint (γ t,w)
  have ht (t : T) : (γ t,w) ∈ D ×ˢ S.f.source := ⟨hd t,hw⟩
  have hu : Continuous F := continuous_iff_continuousAt.mpr (fun t =>
    (S.ann_hol h (ht t)).continuousAt.comp (f := fun v => (γ v,w))
      (hc.continuousAt.prodMk continuousAt_const))
  apply S.horizontal_of_chart hu
  intro t
  let c := S.annChart h S.f.open_source (Subset.refl _)
  refine ⟨S.sheet (γ t),(S.chart _).map_target (S.box_self
    (p := (S.sheet (γ t),w)) ⟨h.inside _ (hd t),hw⟩),?_⟩
  have hv := S.annular_fiber h S.f.open_source (Subset.refl _) (ht t)
  filter_upwards [(hu.continuousAt (x := t)).eventually hv] with y hy
  have e (v : T) : (c (F v)).2 = w := congrArg Prod.snd (c.right_inv (ht v))
  exact hy.symm.trans ((e y).trans ((e t).symm.trans hv.self_of_nhds))

end Data

end
end ANNS.ChapterIV.Suspension
