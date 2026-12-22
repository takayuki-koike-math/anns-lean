module

public import ANNSUedaBridge.SemipositiveWeights

/-! # ANNS V.2.1. Compact support is not needed for local divergence. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
variable {φ θ : J → X → ℝ} {i j : J}

namespace Weights
theorem diverges (h : Weights D U φ) (ho : IsOpen U) (hz : Z ⊆ U) :
    Diverges Z (D.psi φ) := by
  apply tendsto_atTop.mpr
  intro M
  apply eventually_punctured_iff.mpr
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover hp)
  have hc := (h.potential i).continuous.continuousAt
    (((D.op i).inter ho).mem_nhds ⟨hi,hz hp⟩)
  have hd := ((D.hol i).continuousOn.continuousAt ((D.op i).mem_nhds hi)).norm
  let b := (φ i p - 1 - M) / 2
  have he : ‖D.eqn i p‖ < Real.exp b := by
    rw [(D.vanishes i p hi).mpr hp,norm_zero]
    exact Real.exp_pos _
  apply eventually_inf_principal.mpr
  filter_upwards [hc.eventually (lt_mem_nhds (sub_one_lt (φ i p))),
    hd.eventually (gt_mem_nhds he),(D.op i).mem_nhds hi,ho.mem_nhds (hz hp)]
    with x hl hu h' hx hn
  have hg : Real.log ‖D.eqn i x‖ < b :=
    (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (D.nz i x ⟨h',hn⟩))).mpr hu
  rw [h.formula h' hx hn,logSq]
  change φ i p - 1 < φ i x at hl
  unfold b at hg
  linarith

end Weights

end
end ANNS.ChapterV.DiscWeights
