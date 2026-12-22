module

public import ANNSUeda.Suspension.BaseAtlas
public import ANNSUeda.RegularCurve

/-! # ANNS IV.7. The compact smooth elliptic curve is a holomorphic retract. -/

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

theorem chart_hol (a : ℂ) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (S.chart a) (S.chart a).source :=
  fun _ hx => (contMDiffAt_of_mem_maximalAtlas (S.chart_maximal a) hx).contMDiffWithinAt

theorem smooth : SmoothCurve.Smooth S.center := by
  intro x _
  obtain ⟨a,hx⟩ := S.chart_cover x
  exact ⟨S.chart a,hx,S.chart_hol a,
    fun _ hy => (S.point_hol hy.1).contMDiffWithinAt, fun _ hy => S.chart_center hy⟩

theorem down_hol :
    letI := S.lattice.chartedSpace
    ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ S.down := by
  let := S.lattice.chartedSpace
  let := Translation.manifold S.lattice
  intro x
  obtain ⟨a,hx⟩ := S.chart_cover x
  have hc := contMDiffAt_of_mem_maximalAtlas (S.chart_maximal a) hx
  have h := (Translation.hol S.lattice _).comp x (contDiff_fst.contMDiff.contMDiffAt.comp x hc)
  exact h.congr_of_eventuallyEq (by
    filter_upwards [(S.chart a).open_source.mem_nhds hx] with y hy
    exact S.down_chart hy)

theorem zero_hol :
    letI := S.lattice.chartedSpace
    ContMDiff 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ S.zeroSection := by
  let := S.lattice.chartedSpace
  let := Translation.manifold S.lattice
  intro x
  let z := (S.fundamental x).choose
  have hz : S.base z = x := (S.fundamental x).choose_spec.1
  let e := S.lattice.liftChart z
  have ht : z ∈ e.target := S.lattice.local_homeomorph.self_mem_localInverseAt_target
  have he : e.symm z = x := by simp only [e,S.lattice.liftChart_symm]; exact hz
  have hx : x ∈ e.source := he ▸ e.map_target ht
  have hex : e x = z := by rw [← he]; exact e.right_inv ht
  have hl : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (Translation.chart_maximal S.lattice z) hx
  have hs : e x ∈ S.strip := hex.symm ▸ S.fundamental_mem x
  have hf : ContDiff ℂ ∞ (fun z : ℂ => (z,(0:ℂ))) := contDiff_id.prodMk contDiff_const
  have h := (S.point_hol (S.middle hs)).comp x (hf.contMDiff.contMDiffAt.comp x hl)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx,
    hl.continuousAt.preimage_mem_nhds (S.open_strip.mem_nhds hs)] with y hy hv
  have hq : S.base (e y) = y := by
    have he' := e.left_inv hy
    rw [show (e.symm : ℂ → Torus) = S.base from S.lattice.liftChart_symm z] at he'
    exact he'
  exact (congrArg S.zeroSection hq.symm).trans (S.point_zero (z := e y) hv).symm

theorem zero_continuous : Continuous S.zeroSection := by
  let := S.lattice.chartedSpace
  exact S.zero_hol.continuous

theorem compact : IsCompact S.center := isCompact_range S.zero_continuous

theorem connected : IsConnected S.center := isConnected_range S.zero_continuous

theorem embedding : Topology.IsClosedEmbedding S.zeroSection :=
  S.zero_continuous.isClosedEmbedding S.down_zero.injective

end Data

end
end ANNS.ChapterIV.Suspension
