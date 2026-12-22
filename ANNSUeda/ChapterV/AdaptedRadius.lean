module

public import ANNSUeda.ChapterV.WeightDomination
public import ANNSUeda.ChapterV.Power

/-! # ANNS V.4.4–5. Divisor radii from local frames and their vanishing filter. -/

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

/-- For the upper estimate it suffices that r be positive off the support
and bounded above by a multiple of a defining function of the divisor. -/
def Adapted (D : Divisor E Z J) (r : X → ℝ) : Prop :=
  ∀ x ∈ Z,∃ (i : J) (K : ℝ),x ∈ D.patch i ∧ 0 < K ∧
    ∀ᶠ y in 𝓝[Zᶜ] x, 0 < r y ∧ r y ≤ K * ‖D.eqn i y‖

/-- Local data of the reference metric. Only continuity and positivity
of the frame norm are used, so smooth metrics are included. -/
def MetricScale (D : Divisor E Z J) (r : X → ℝ) : Prop :=
  ∀ i x, x ∈ D.patch i → x ∈ Z →
    ∃ b : X → ℝ,ContinuousAt b x ∧ 0 < b x ∧
      ∀ᶠ y in 𝓝 x, r y = ‖D.eqn i y‖ * b y

theorem MetricScale.adapted (h : MetricScale D r) : Adapted D r := by
  intro x hz
  obtain ⟨i,hx⟩ := mem_iUnion.mp (D.cover hz)
  obtain ⟨b,hc,hp,he⟩ := h i x hx hz
  refine ⟨i,b x+1,hx,by linarith,?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [he,hc.eventually (lt_mem_nhds hp),
    hc.eventually (gt_mem_nhds (lt_add_one _)),(D.op i).eventually_mem hx] with y hy hl hu hn hm
  rw [hy,mul_comm]
  exact ⟨mul_pos hl (norm_pos_iff.mpr (D.nz _ _ ⟨hn,hm⟩)),
    mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)⟩

theorem Adapted.scale (h : Adapted D r) : Scale Z r := by
  rw [Scale,tendsto_nhdsWithin_iff]
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    apply eventually_punctured_iff.mpr
    intro x hx
    obtain ⟨i,K,hi,_,hr⟩ := h x hx
    have hh : Tendsto (fun y => K * ‖D.eqn i y‖) (𝓝 x) (𝓝 0) := by
      have ht := ((D.hol i).continuousOn.continuousAt ((D.op i).mem_nhds hi)).norm.tendsto
      simpa [(D.vanishes i x hi).mpr hx] using ht.const_mul K
    filter_upwards [hr,(hh.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds]
      with y hy hy'
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hy.1]
    exact hy.2.trans_lt hy'
  apply eventually_punctured_iff.mpr
  intro x hx
  obtain ⟨_,_,_,_,hh⟩ := h x hx
  exact hh.mono fun _ hy => hy.1

end DiscWeights

end
end ANNS.ChapterV
