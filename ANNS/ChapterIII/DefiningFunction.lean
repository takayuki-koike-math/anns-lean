module

public import ANNS.ChapterIII.DefiningDivision

/-! # ANNS III.1.12(i)–(ii). Regular zero sets and the first derivative of a change of equation -/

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

variable {M : Set E} {a : E → ℝ}

/-- A local defining function at x. The nonvanishing condition propagates to
a neighborhood, by continuity of the derivative. -/
structure Defines (M : Set E) (k : ℕ∞) (ρ : E → ℝ) (x : E) : Prop where
  mem : x ∈ M
  regularity : Near k ρ x
  zeroSet : ∀ᶠ y in 𝓝 x, y ∈ M ↔ ρ y = 0
  regular : fderiv ℝ ρ x ≠ 0

theorem Defines.zero (h : Defines M k ρ x) : ρ x = 0 := h.zeroSet.self_of_nhds.mp h.mem

theorem Defines.near (h : Defines M k ρ x) (hk : (k : ℕ∞ω) ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ M → Defines M k ρ y := by
  have h₀ : ContDiffAt ℝ k ρ x := Filter.Eventually.self_of_nhds h.regularity
  have hc := (h₀.continuousAt_fderiv hk).eventually_ne h.regular
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k ρ y := h.regularity
  filter_upwards [he.eventually_nhds,h.zeroSet.eventually_nhds,hc] with y h₁ h₂ h₃
  exact fun hy ↦ ⟨hy,h₁,h₂,h₃⟩

theorem first_change (hd : DifferentiableAt ℝ ρ x) (ha : DifferentiableAt ℝ a x)
    (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y) (hz : ρ x = 0) :
    fderiv ℝ σ x = a x • fderiv ℝ ρ x := by
  have h : σ =ᶠ[𝓝 x] fun y ↦ a y * ρ y := he
  rw [h.fderiv_eq,fderiv_fun_mul ha hd,hz,zero_smul,add_zero]

theorem factor_ne_zero (hd : DifferentiableAt ℝ ρ x) (ha : DifferentiableAt ℝ a x)
    (he : ∀ᶠ y in 𝓝 x, σ y = a y * ρ y) (hz : ρ x = 0) (hs : fderiv ℝ σ x ≠ 0) :
    a x ≠ 0 := by
  intro h
  exact hs (by rw [first_change hd ha he hz,h,zero_smul])

variable [CompleteSpace E]

theorem factor (hr : Defines M (k+1) ρ x) (hs : Defines M (k+1) σ x)
    (hk : (k : ℕ∞ω) ≠ 0) :
    ∃ a : E → ℝ, Near k a x ∧ ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ σ y = a y * ρ y := by
  have h : ∀ᶠ y in 𝓝 x, ρ y = 0 → σ y = 0 := by
    filter_upwards [hr.zeroSet,hs.zeroSet] with y hy hz using fun he ↦ hz.mp (hy.mpr he)
  obtain ⟨a,ha,he⟩ := divide hr.regularity hs.regularity hr.zero hr.regular h
  have hd := (show ContDiffAt ℝ k a x from Filter.Eventually.self_of_nhds ha).differentiableAt hk
  have hρ := (show ContDiffAt ℝ ↑(k+1) ρ x from Filter.Eventually.self_of_nhds hr.regularity)
    |>.differentiableAt (by simp)
  exact ⟨a,ha,(hd.continuousAt.eventually_ne
    (factor_ne_zero hρ hd he hr.zero hs.regular)).and he⟩

theorem mini_exercise_1_12_i (hr : Defines M 2 ρ x) (hs : Defines M 2 σ x) :
    ∃ a : E → ℝ, Near 1 a x ∧ ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ σ y = a y * ρ y :=
  factor (k := 1) hr hs (by simp)

theorem mini_exercise_1_12_smooth (hr : Defines M ⊤ ρ x) (hs : Defines M ⊤ σ x) :
    ∃ a : E → ℝ, Near ⊤ a x ∧ ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ σ y = a y * ρ y :=
  factor (k := ⊤) (by simpa) (by simpa) (by simp)

end ANNS.ChapterIII.Defining
