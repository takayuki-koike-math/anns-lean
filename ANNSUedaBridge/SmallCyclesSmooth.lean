module

public import ANNSUedaBridge.SmallCyclesLeaf

/-! # ANNS IV.7.4. Adapted charts at every point of a periodic leaf. -/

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
open Metric ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
variable {x y : S.Surface} {b u v : ℂ}

variable {S}
namespace Periodic
variable (h : S.Periodic w)
include h

theorem chart (hx : x ∈ (S.chart a).source) :
    x ∈ S.cycleCurve w ↔ (S.chart a x).2 ∈ S.cycle w := by
  have he := h.member (S.chart_window hx)
  rwa [S.point_chart hx] at he

theorem smooth : SmoothCurve.Smooth (S.cycleCurve w) := by
  intro x hc
  obtain ⟨a,hx⟩ := S.chart_cover x
  let t := (S.chart a x).2
  have ht : t ∈ S.cycle w := (h.chart hx).mp hc
  let V := (S.cycle w \ {t})ᶜ
  have hv : V ∈ 𝓝 t :=
    h.finite.sdiff.isClosed.isOpen_compl.mem_nhds (fun he => he.2 rfl)
  let U := interior {y | (S.chart a y).2 ∈ V}
  have hu : x ∈ U := mem_interior_iff_mem_nhds.mpr
    (((S.chart a).continuousAt hx).snd hv)
  let e := ((S.chart a).restrOpen U isOpen_interior).transHomeomorph
    (Homeomorph.subRight ((0,t) : ℂ × ℂ))
  refine ⟨e,⟨hx,hu⟩,?_,?_,?_⟩
  · intro y hy
    have hb : ContDiff ℂ ∞ (fun p : ℂ × ℂ => p - (0,t)) := by fun_prop
    exact (hb.contMDiff.contMDiffAt.comp y ((S.chart_hol a).contMDiffAt
      ((S.chart a).open_source.mem_nhds hy.1))).contMDiffWithinAt
  · intro p hp
    have hb : ContDiff ℂ ∞ (fun q : ℂ × ℂ => q + (0,t)) := by fun_prop
    have hw : p + (0,t) ∈ S.window := hp.1.1
    exact ((S.point_hol hw).comp p hb.contMDiff.contMDiffAt).contMDiffWithinAt
  intro y hy
  change y ∈ S.cycleCurve w ↔ (S.chart a y).2 - t = 0
  have he : (S.chart a y).2 ∈ V := interior_subset (s := {q | (S.chart a q).2 ∈ V}) (a := y) hy.2
  rw [h.chart (a := a) hy.1,sub_eq_zero]
  exact ⟨fun hq => by_contra (fun hn => he ⟨hq,hn⟩),fun eq => eq.symm ▸ ht⟩

end Periodic
end Data

end
end ANNS.ChapterIV.Suspension
