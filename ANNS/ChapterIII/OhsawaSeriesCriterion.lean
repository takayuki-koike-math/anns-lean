module

public import ANNS.ChapterIII.OhsawaSeriesBound

/-! # ANNS III.2.196. A Baire criterion for continuity using convergent series of representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem continuous_of_local_bound [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] (L : V →ₗ[ℂ] F)
    {M : ℝ} (h : ∀ᶠ v in 𝓝 0, ‖L v‖ ≤ M) : Continuous L := by
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,p⟩ := NormedSpace.exists_lt_norm ℂ ℂ (M/ε)
  have e : Tendsto (fun v : V => c • v) (𝓝 0) (𝓝 0) := by
    have l : Continuous (fun v : V => c • v) := continuous_const.smul continuous_id
    simpa only [smul_zero] using l.tendsto 0
  filter_upwards [e.eventually h] with x hx
  rw [map_smul,norm_smul] at hx
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left (hx.trans_lt ((div_lt_iff₀ hε).mp p)) (norm_nonneg _)

def Controlled (B : ℕ → ℕ → Set V) (x y : ℕ → V) : Prop :=
  ∀ k, ∃ m, ∀ᶠ i in atTop, x i ∈ B k m ∧ y i ∈ B k m

omit [AddCommGroup V] [Module ℂ V] in
theorem continuous_by_series [CompleteSpace E] [CompleteSpace F]
    (f : E →ₗ[ℂ] F) (u : E → V) (B : ℕ → ℕ → Set V)
    (cover : ∀ k x, ∃ m, x ∈ B k m)
    (step : ∀ x y : ℕ → E, Controlled B (u ∘ x) (u ∘ y) →
      ∀ z w, Tendsto (seriesSum x y) atTop (𝓝 z) →
      Tendsto (seriesSum (f ∘ x) (f ∘ y)) atTop (𝓝 w) → f z = w) : Continuous f := by
  obtain ⟨m,h⟩ := nonmeagre_piece (E := E) (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
    (fun m => {x | ‖f x‖ ≤ (m : ℝ)}) (fun x => exists_nat_ge (‖f x‖))
  obtain ⟨S,d,b,a⟩ := nonmeagre_chain h (fun k j => u ⁻¹' B k j)
    (fun k x => cover k (u x))
  apply continuous_of_local_bound f (M := 4*(m:ℝ))
  filter_upwards [difference_series S d] with z hz
  obtain ⟨x,y,i,r⟩ := hz
  have C : Controlled B (u ∘ x) (u ∘ y) := by
    intro k
    obtain ⟨j,p⟩ := a k
    refine ⟨j,?_⟩
    filter_upwards [p] with n hn using ⟨hn (i n).1,hn (i n).2⟩
  obtain ⟨w,t,s⟩ := series_limit (f ∘ x) (f ∘ y) (M := (m:ℝ))
    (fun j => ⟨(b j (i j).1).2,(b j (i j).2).2⟩)
  rwa [step x y C z w r t]

end ANNS.ChapterIII.Ohsawa.ClosedRange

