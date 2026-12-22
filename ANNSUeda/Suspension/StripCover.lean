module

public import ANNSUeda.Suspension.EllipticCurve
public import ANNSUeda.Order

/-! # ANNS IV.7. A transverse equation generates the actual ideal of the zero section. -/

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

open SmoothCurve

def wcoord (a : ℂ) (x : S.Surface) := (S.chart a x).2

theorem wcoord_hol (a : ℂ) : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.wcoord a)
    (S.chart a).source :=
  contDiff_snd.contMDiff.comp_contMDiffOn (S.chart_hol a)

theorem wcoord_point {a : ℂ} (hp : p ∈ S.box a) : S.wcoord a (S.point p) = p.2 :=
  congrArg Prod.snd (S.chart_point hp)

theorem wcoord_deriv {a : ℂ} (hp : p ∈ S.box a) :
    deriv (fun t => S.wcoord a (S.point (p.1,t))) p.2 = 1 := by
  have ht : ContinuousAt (fun t : ℂ => (p.1,t)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hv : (fun t => S.wcoord a (S.point (p.1,t))) =ᶠ[𝓝 p.2] id := by
    filter_upwards [ht.preimage_mem_nhds ((S.open_box a).mem_nhds hp)] with t h
    exact S.wcoord_point h
  rw [hv.deriv_eq, (hasDerivAt_id p.2).deriv]

def cover : Cover S.center ℂ univ where
  ambient_isOpen := isOpen_univ
  domain a := (S.chart a).source
  isOpen a := (S.chart a).open_source
  subordinate _ := subset_univ _
  covers x _ := mem_iUnion.mpr (S.chart_cover x)
  coord := S.wcoord
  holomorphic := S.wcoord_hol
  zero_iff _ _ hx := (S.chart_center hx).symm
  generates a x hx := by
    have hc := S.smooth.reduced S.compact.isClosed
    refine Ueda.Oka.generates_of_transverse_derivative S.center hc _ (S.chart a).open_source
      (S.wcoord a) (S.wcoord_hol a) (fun _ h => (S.chart_center h.2).mp h.1)
      x hx.1 hx.2 (S.chart a) hx.2 (fun _ h => (S.point_hol h.1).contMDiffWithinAt) ?_
    exact (S.wcoord_deriv ((S.chart a).map_source hx.2)).trans_ne one_ne_zero

end Data

end
end ANNS.ChapterIV.Suspension
