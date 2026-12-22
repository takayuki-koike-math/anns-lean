module

public import ANNSUedaBridge.RotationCriterion

/-! # ANNS V.3.6. Removing the logarithmic singularity in the scaled atlas. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Horizontal
namespace Data
variable (S : Data) {z w a : ℂ} {p : ℂ × ℂ} {ψ : S.Surface → ℝ}

variable {φ : Option ℂ → S.Surface → ℝ}


def regularPart (φ : Option ℂ → S.Surface → ℝ) (a : ℂ) (p : ℂ × ℂ) : ℝ :=
  φ (some a) (S.point p) - logSq (S.scale p.1)

def regular (φ : Option ℂ → S.Surface → ℝ) (p : ℂ × ℂ) := S.regularPart φ p.1 p

variable (h : DiscWeights.Weights (E := ℂ × ℂ) (S.divisor.complete S.compact.isClosed) univ φ)
include h

theorem regularPart_cont (hp : p ∈ S.box a) : ContinuousAt (S.regularPart φ a) p := by
  have hx : S.point p ∈ (S.chart a).source := (S.chart a).map_target hp
  have hc : ContinuousAt (φ (some a)) (S.point p) :=
    (Potential.continuous (E := ℂ × ℂ) (h.potential (some a))).continuousAt (inter_mem
      ((S.chart a).open_source.mem_nhds hx) univ_mem)
  have hl := ((S.scale_hol p.1).continuousAt.comp (continuous_fst.continuousAt
    (x := p))).norm.log (norm_ne_zero_iff.mpr (S.scale_ne p.1))
  exact (hc.comp (S.point_hol hp.1).continuousAt).sub (hl.add hl)

theorem regularPart_eq (hp : p ∈ S.box a) (hn : p.2 ≠ 0) :
    S.regularPart φ a p = S.alongLeaf (φ none) p.2 p.1 + logSq p.2 := by
  have hx : S.point p ∈ (S.chart a).source := (S.chart a).map_target hp
  have he : φ (some a) (S.point p) =
      φ none (S.point p) + logSq (S.weight a (S.point p) * S.wcoord a (S.point p)) :=
    h.law (some a) none _ hx ((S.point_center hp.1).not.mpr hn) trivial
  unfold regularPart alongLeaf
  rw [he,S.wcoord_point hp,weight,S.chart_point hp,logSq_mul (S.scale_ne _) hn]
  simp only [Prod.mk.eta]
  ring

end Data

end
end ANNS.ChapterIV.Suspension
