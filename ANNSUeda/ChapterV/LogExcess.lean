module

public import ANNSUeda.ChapterV.AdaptedRadius
public import ANNSUeda.ChapterV.Uniform

/-! # ANNS V.4.4–5. Uniform comparison of the glued nonnegative function with a logarithm. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

namespace PshMetric

theorem upper (h : PshMetric D φ) (i : J) (hx : x ∈ D.patch i) :
    ∃ B : ℝ,∀ᶠ y in 𝓝 x,φ i y ≤ ↑B := by
  obtain ⟨B,hb⟩ : ∃ B : ℝ,φ i x < ↑B := by
    cases φ i x with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe y => exact ⟨y+1,WithBot.coe_lt_coe.mpr (lt_add_one _)⟩
  have hh := (h.psh i).upper x hx _ hb
  rw [nhdsWithin_eq_nhds.mpr ((D.op i).mem_nhds hx)] at hh
  exact ⟨B,hh.mono fun _ he => he.le⟩

theorem estimate (h : PshMetric D φ) {i : J} {K B : ℝ} (hK : 0 < K)
    (hx : x ∈ D.patch i \ Z) (hu : φ i x ≤ ↑B) (hr : 0 < r x)
    (hk : r x ≤ K * ‖D.eqn i x‖) (h1 : r x ≤ 1) :
    D.excess φ x + 2 * Real.log (r x) ≤ max 0 (B + 2 * Real.log K) := by
  have hw := norm_pos_iff.mpr (D.nz i x hx)
  have hl := Real.log_le_log hr hk
  rw [Real.log_mul hK.ne' hw.ne'] at hl
  rw [h.formula i x hx]
  apply le_sub_iff_add_le.mp
  rw [← WithBot.coe_le_coe,coe_positive,sup_le_iff]
  constructor
  · refine (add_le_add_left hu _).trans ?_
    rw [← WithBot.coe_add,WithBot.coe_le_coe,logSq]
    linarith [le_max_right (0:ℝ) (B + 2 * Real.log K)]
  rw [WithBot.coe_le_coe]
  linarith [le_max_left (0:ℝ) (B + 2 * Real.log K),Real.log_nonpos hr.le h1]

theorem log_bound (h : PshMetric D φ) (hc : IsCompact Z) (hr : Adapted D r) :
    ∃ C : ℝ,∀ᶠ x in punctured Z,D.excess φ x ≤ C - 2 * Real.log (r x) := by
  suffices hs : BoundedAbove Z (fun x => D.excess φ x + 2 * Real.log (r x)) by
    obtain ⟨C,hC⟩ := hs
    exact ⟨C,hC.mono fun _ hx => le_sub_iff_add_le.mpr hx⟩
  rw [bounded_local hc]
  intro x hx
  obtain ⟨i,K,hi,hK,hg⟩ := hr x hx
  obtain ⟨B,hb⟩ := h.upper i hi
  have h1 : ∀ᶠ y in punctured Z,r y < 1 :=
    (tendsto_nhdsWithin_iff.mp hr.scale).1.eventually (gt_mem_nhds one_pos)
  refine ⟨max 0 (B + 2 * Real.log K),?_⟩
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,hg,self_mem_nhdsWithin,
    ((D.op i).eventually_mem hi).filter_mono nhdsWithin_le_nhds,
    eventually_punctured_iff.mp h1 x hx] with y hy hy' hn hi' ht
  exact h.estimate hK ⟨hi',hn⟩ hy hy'.1 hy'.2 ht.le

end PshMetric

end DiscWeights

end
end ANNS.ChapterV
