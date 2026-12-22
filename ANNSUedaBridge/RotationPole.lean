module

public import ANNSUedaBridge.RotationMontel

/-! # ANNS V.3.6. High level sets for a transverse logarithmic pole. -/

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

def LogPole (H : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, Tendsto (fun z => H z + logSq z) (𝓝[≠] (0:ℂ)) (𝓝 c)

open Metric
local notation "F₀" => 𝓝[≠] (0:ℂ)
namespace LogPole
variable {H : ℂ → ℝ} {f : ℂ → ℂ} {C : ℝ}

theorem diverges (h : LogPole H) : Tendsto H F₀ atTop := by
  obtain ⟨a,ha⟩ := h
  have ht := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [ha.eventually (lt_mem_nhds (sub_one_lt a)),
    ht.eventually (eventually_le_atBot ((a-1-M)/2))] with z hb hc
  change a-1 < H z + (Real.log ‖z‖ + Real.log ‖z‖) at hb
  change Real.log ‖z‖ ≤ _ at hc
  linarith

theorem localize {P : ℂ → Prop} (hp : ∀ᶠ z in F₀, P z) (H : ℂ → ℝ) (C : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, z ≠ 0 → H z + logSq z ≤ C → M ≤ H z → P z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨C - (Real.log r + Real.log r) + 1,fun z hn hz ht => h ⟨?_,hn⟩⟩
  rw [mem_ball,dist_zero_right]
  by_contra! he
  have hc := Real.log_le_log hr he
  unfold logSq at hz
  linarith

theorem origin {z : ℕ → ℂ} (hb : ∀ n, z n ≠ 0 ∧ H (z n) + logSq (z n) ≤ C)
    (ht : Tendsto (fun n => H (z n)) atTop atTop) : Tendsto z atTop F₀ := by
  intro s hs
  obtain ⟨M,hM⟩ := localize (P := fun w => w ∈ s) hs H C
  change ∀ᶠ n in atTop, z n ∈ s
  filter_upwards [ht.eventually (eventually_ge_atTop M)] with n hn
  exact hM _ (hb n).1 (hb n).2 hn

theorem trap (h : LogPole H) (hf : Tendsto f F₀ F₀) {P : ℂ → Prop}
    (hp : ∀ᶠ z in F₀, P z) :
    ∃ (V : Set ℂ) (C : ℝ), V ∈ F₀ ∧
      (∀ z ∈ V, z ≠ 0 ∧ H z + logSq z ≤ C) ∧
      (∀ z ∈ V, P z) ∧ ∀ z ∈ V, H z ≤ H (f z) → f z ∈ V := by
  have hdiv := h.diverges
  obtain ⟨c,hc⟩ := h
  let C := c + 1
  let Q := fun z => z ≠ 0 ∧ H z + logSq z ≤ C
  have hQ : ∀ᶠ z in F₀, Q z := (show ∀ᶠ z in F₀, z ≠ 0 from self_mem_nhdsWithin).and
    ((hc.eventually (gt_mem_nhds (lt_add_one c))).mono fun _ h => le_of_lt h)
  obtain ⟨M,hM⟩ := localize (hp.and (hf.eventually hQ)) H C
  refine ⟨{z | Q z ∧ M ≤ H z},C,hQ.and (hdiv.eventually (eventually_ge_atTop M)),
    fun _ e => e.1,fun _ e => (hM _ e.1.1 e.1.2 e.2).1,fun _ e le =>
      ⟨(hM _ e.1.1 e.1.2 e.2).2,e.2.trans le⟩⟩

end LogPole

end
end ANNS.ChapterIV.Suspension
