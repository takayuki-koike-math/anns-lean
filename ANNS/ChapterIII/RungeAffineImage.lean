module

public import ANNS.ChapterIII.RungeEntireAlgebra
public import ANNS.ChapterIII.EmbeddedImage

/-! # ANNS III.2.179. Recognizing a closed analytic image in an affine chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

theorem image_at (hF : A.Embedding B F) (ha : B.Admits a)
    (x : X) (hx : F x ∈ a.e.source) :
    Oka.Second.AnalyticSetAt (a.e.symm ⁻¹' range F) (a.e (F x)) := by
  obtain ⟨r,_,q,hq,hxq,v,hv,_,he⟩ := hF.equations_at x
  have hg : AnalyticAt ℂ (q.e ∘ a.e.symm) (a.e (F x)) := (ha.transition hq hx hxq).2
  have ht : AnalyticAt ℂ v ((q.e ∘ a.e.symm) (a.e (F x))) := by
    rw [comp_apply,a.e.left_inv hx]; exact hv
  refine ⟨r,fun i w => v ((q.e ∘ a.e.symm) w) i,
    (analyticAt_pi_iff.mp (ht.comp hg)),?_⟩
  filter_upwards [(a.e.tendsto_symm hx).eventually he] with z hz
  exact hz.trans (funext_iff)

theorem analytic_image (hF : A.ProperEmbedding B F) (ha : B.Admits a)
    (ht : a.e.target = univ) (z : H a.dim) :
    Oka.Second.AnalyticSetAt (a.e.symm ⁻¹' range F) z := by
  have hz : z ∈ a.e.target := ht.symm ▸ mem_univ _
  by_cases h : a.e.symm z ∈ range F
  · obtain ⟨x,hx⟩ := h
    have hm := image_at hF.toEmbedding ha x (hx.symm ▸ a.e.map_target hz)
    rwa [hx,a.e.right_inv hz] at hm
  have hc := hF.proper.isClosedMap.isClosed_range
  refine ⟨1,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
  filter_upwards [(a.e.symm.continuousAt hz).eventually
    (hc.isOpen_compl.eventually_mem h)] with w hw
  exact ⟨fun hy => (hw hy).elim,fun hy => (one_ne_zero (hy 0)).elim⟩

end ANNS.ChapterIII.CurveRunge
