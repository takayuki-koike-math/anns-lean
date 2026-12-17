module

public import ANNS.ChapterIII.HorizontalSection

/-! # ANNS III.1.16(iv). Levi flatness if and only if the complex tangent distribution is involutive -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

open Cartesian VectorField

variable {U V U' V' : H n → H n}

/-- The bracket of the germs of all C^k horizontal sections lies in the real
distribution H at x. Local extensions may be used by `bracket_congr`. -/
def InvolutiveAt (M : Set (H n)) (k : ℕ∞) (ρ : H n → ℝ) (x : H n) : Prop :=
  ∀ U V : H n → H n, Near k U x → Near k V x →
    Horizontal M ρ x U → Horizontal M ρ x V → lieBracket ℝ U V x ∈ tangent ρ x

theorem flat_iff_involutive {k : ℕ∞} (hk : 1 ≤ k) (hr : Defines M (k+1) ρ x) :
    FlatAt ρ x ↔ InvolutiveAt M k ρ x := by
  have hρ : Defines M 2 ρ x := by
    refine ⟨hr.mem,?_,hr.zeroSet,hr.regular⟩
    have h : (2:ℕ∞ω) ≤ (↑k+1) := by
      have hh : (1:ℕ∞ω) ≤ k := by exact_mod_cast hk
      exact (by norm_num : (2:ℕ∞ω) ≤ 1+1).trans (add_le_add_left hh 1)
    filter_upwards [hr.regularity] with y hy
    exact (show ContDiffAt ℝ (↑k+1) ρ y from hy).of_le h
  have hd {W : H n → H n} (h : Near k W x) : DifferentiableAt ℝ W x :=
    (show ContDiffAt ℝ k W x from Filter.Eventually.self_of_nhds h).differentiableAt
      (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk).ne')
  rw [flat_iff_ddc (Filter.Eventually.self_of_nhds hρ.regularity)]
  constructor
  · intro h U V hu hv hU hV
    exact (bracket_horizontal_iff hρ hU hV (hd hu) (hd hv)).mpr
      (h _ (hU.self_of_nhds hr.mem) _ (hV.self_of_nhds hr.mem))
  · intro h u hu v hv
    obtain ⟨U,hU,eu,hu'⟩ := horizontal_extension hr hu
    obtain ⟨V,hV,ev,hv'⟩ := horizontal_extension hr hv
    have h₁ : Horizontal M ρ x U := hu'.mono fun _ h _ ↦ h
    have h₂ : Horizontal M ρ x V := hv'.mono fun _ h _ ↦ h
    rw [← eu,← ev]
    exact (bracket_horizontal_iff hρ h₁ h₂ (hd hU) (hd hV)).mp (h U V hU hV h₁ h₂)

theorem mini_exercise_1_16_iv (hr : Defines M ⊤ ρ x) :
    FlatAt ρ x ↔ InvolutiveAt M ⊤ ρ x :=
  flat_iff_involutive le_top (by simpa)

theorem flat_C2 (hr : Defines M 2 ρ x) :
    FlatAt ρ x ↔ InvolutiveAt M 1 ρ x :=
  flat_iff_involutive le_rfl hr

def LeviFlat (M : Set (H n)) : Prop :=
  ∀ x ∈ M, ∃ ρ, Defines M 2 ρ x ∧ FlatAt ρ x

def InvolutiveOn (M : Set (H n)) : Prop :=
  ∀ x ∈ M, ∀ ρ, Defines M ⊤ ρ x → InvolutiveAt M ⊤ ρ x

theorem smooth_defines (hr : Defines M ⊤ ρ x) : Defines M 2 ρ x := by
  refine ⟨hr.mem,?_,hr.zeroSet,hr.regular⟩
  filter_upwards [hr.regularity] with y hy
  exact (show ContDiffAt ℝ ∞ ρ y from hy).of_le (by simp)

theorem flat_iff_involutive_on (hM : ∀ x ∈ M, ∃ ρ, Defines M ⊤ ρ x) :
    LeviFlat M ↔ InvolutiveOn M := by
  constructor
  · intro h x hx ρ hr
    obtain ⟨σ,hs,hf⟩ := h x hx
    exact (mini_exercise_1_16_iv hr).mp ((remark_1_13 hs (smooth_defines hr)).1.mpr hf)
  · intro h x hx
    obtain ⟨ρ,hr⟩ := hM x hx
    exact ⟨ρ,smooth_defines hr,(mini_exercise_1_16_iv hr).mpr (h x hx ρ hr)⟩

end ANNS.ChapterIII.Hypersurface
