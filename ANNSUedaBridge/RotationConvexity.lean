module

public import ANNSUedaBridge.RotationPole

/-! # ANNS V.3.6. The differences cannot increase strictly along a high orbit. -/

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
open Metric
local notation "F₀" => 𝓝[≠] (0:ℂ)
namespace LogPole
variable {H : ℂ → ℝ} {f : ℂ → ℂ} {C : ℝ}

def ConvexStep (H : ℂ → ℝ) (f : ℂ → ℂ) :=
  ∀ᶠ z in F₀, H (f z) - H z ≤ H (f (f z)) - H (f z)

theorem no_gain (h : LogPole H) (hf : Tendsto f F₀ F₀)
    (hc : ConvexStep H f) (hd : Tendsto (fun z => H (f z) - H z) F₀ (𝓝 0)) :
    ∀ᶠ z in F₀, H (f z) ≤ H z := by
  obtain ⟨V,C,hV,hb,hc',hv⟩ := h.trap hf hc
  filter_upwards [hV] with w hw
  by_contra! hi
  let δ := H (f w) - H w
  have hp : 0 < δ := sub_pos.mpr hi
  let z := fun n : ℕ => f^[n] w
  have hs (n : ℕ) : z (n+1) = f (z n) := iterate_succ_apply' _ _ _
  have hstep (n : ℕ) : z n ∈ V ∧ δ ≤ H (f (z n)) - H (z n) ∧
      H w + n * δ ≤ H (z n) := by
    induction n with
    | zero => exact ⟨hw,le_rfl,by simp [z]⟩
    | succ n ih =>
      rw [hs,Nat.cast_succ,add_mul,one_mul]
      exact ⟨hv _ ih.1 (by linarith [ih.2.1]),
        ih.2.1.trans (hc' _ ih.1),by linarith [ih.2.1,ih.2.2]⟩
  have ha : Tendsto (fun n : ℕ => H w + (n:ℝ)*δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have ht := origin (z := z) (H := H) (fun n => hb _ (hstep n).1)
    (tendsto_atTop_mono (fun n => (hstep n).2.2) ha)
  obtain ⟨n,hn⟩ := ((hd.comp ht).eventually (gt_mem_nhds hp)).exists
  exact (hstep n).2.1.not_gt hn

end LogPole

end
end ANNS.ChapterIV.Suspension
