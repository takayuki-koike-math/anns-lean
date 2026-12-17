module

public import ANNS.ChapterIII.DefiningCoordinates
public import ANNS.ChapterIII.FlatDivision

/-! # ANNS III.1.12(i). Local division by a regular real defining function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 495000

namespace ANNS.ChapterIII.Defining

open Set Filter Function
open scoped Topology ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ρ σ : E → ℝ} {x : E} {k : ℕ∞}

open Metric
variable [CompleteSpace E]

theorem divide (hr : Near (k+1) ρ x) (hs : Near (k+1) σ x)
    (hz : ρ x = 0) (h : fderiv ℝ ρ x ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, ρ y = 0 → σ y = 0) :
    ∃ a : E → ℝ, Near k a x ∧ ∀ᶠ y in 𝓝 x, σ y = a y * ρ y := by
  obtain ⟨Φ,hx,hp,h₁,hΦ,hi⟩ := coordinates hr hz h (by simp)
  have h₀ : Φ.symm 0 = x := hp ▸ Φ.left_inv hx
  have htarget : 0 ∈ Φ.target := hp ▸ Φ.map_source hx
  have ht : Tendsto Φ.symm (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using (Φ.continuousAt_symm htarget).tendsto
  let F := σ ∘ Φ.symm
  have hd : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ (↑k + 1) F z ∧ (z.1 = 0 → F z = 0) := by
    filter_upwards [hi,ht.eventually hs,ht.eventually hm,Φ.open_target.mem_nhds htarget]
      with z h₁' h₂' h₃' h₄'
    refine ⟨h₂'.comp z h₁',fun e ↦ h₃' ?_⟩
    rw [← h₁,Φ.right_inv h₄',e]
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp hd
  have hc : ContDiffOn ℝ (↑k + 1) F (ball 0 r) :=
    fun _ h ↦ (hb h).1.contDiffWithinAt
  have hy : Tendsto Φ (𝓝 x) (𝓝 0) := hp ▸ Φ.continuousAt hx
  have hn := hy.eventually (ball_mem_nhds (0 : ℝ × (fderiv ℝ ρ x).ker) hr')
  refine ⟨quotient F ∘ Φ,?_,?_⟩
  · unfold Near
    filter_upwards [hΦ,hn] with y hcy hby
    exact ((quotient_smooth hc).contDiffAt (isOpen_ball.mem_nhds hby)).comp y
      (hcy.of_le (by simp))
  · filter_upwards [hn,Φ.open_source.mem_nhds hx] with y hby hsy
    have he := quotient_identity hc hby
    have h₀' := segment_ball hby (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    rw [segment,zero_mul] at h₀'
    have hv := (hb h₀').2 rfl
    rw [hv,sub_zero,h₁] at he
    change σ (Φ.symm (Φ y)) = _ at he
    rwa [Φ.left_inv hsy] at he

end ANNS.ChapterIII.Defining
