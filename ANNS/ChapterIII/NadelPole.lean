module

public import ANNS.ChapterIII.MultiplierPsh
public import ANNS.ChapterIII.MultiplierModels

/-! # ANNS III.2.134. A logarithmic pole forces a prescribed jet to vanish -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open Hardy Oka.HolGerm Oka.Grauert.Cut VanishingOrder
open scoped Weierstrass

/-- Drop a locally upper bounded summand, even if it assumes the value −∞. -/
theorem Near.drop_upper {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ : X → EReal} {f : X → ℂ} {u : X → ℝ}
    {C : ℝ} {x : X}
    (h : Near μ (fun y ↦ φ y + (u y : EReal)) f x)
    (hb : ∀ᶠ y in 𝓝 x, φ y ≤ C) :
    Near μ (fun y ↦ (u y : EReal)) f x := by
  apply h.dominate (C := Real.exp C)
  filter_upwards [hb] with y hy
  rw [density, density, mul_left_comm, ← EReal.exp_coe, ← EReal.exp_add]
  apply mul_le_mul_right
  apply EReal.exp_monotone
  have hh := EReal.neg_le_neg_iff.mpr (add_le_add hy (le_refl (u y : EReal)))
  calc
    _ = (C : EReal) + -((C : EReal) + (u y : EReal)) := by
      rw [← EReal.coe_add,← EReal.coe_neg,← EReal.coe_neg,← EReal.coe_add]
      congr 1
      ring
    _ ≤ _ := add_le_add le_rfl hh

theorem upper_near {X : Type} [TopologicalSpace X] {u : X → WithBot ℝ}
    (hu : UpperSemicontinuous u) (x : X) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, extended (u y) ≤ C := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, u x < a := by
    cases u x using WithBot.recBotCoe with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe a => exact ⟨a+1,WithBot.coe_lt_coe.mpr (lt_add_one _)⟩
  exact ⟨a,(hu x _ ha).mono fun _ h ↦ extended_mono h.le⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}
    {φ : W ι → EReal} {v : W ι → ℂ}

def pole (d : ℕ) (z : W ι) := ballLog ((Fintype.card ι + d : ℕ) : ℝ) z

theorem order_of_integral {C : ℝ} (hv : AnalyticAt ℂ v 0)
    (hb : ∀ᶠ z in 𝓝 0, φ z ≤ C)
    (hi : Near volume (fun z ↦ φ z + (pole d z : EReal)) v 0) :
    ofFun _ hv ∈ maximal (W ι) ^ (d+1) := by
  have hm : BoundedOff (fun z : W ι ↦ (pole d z : EReal))
      (ballLog ((Fintype.card ι + d : ℕ) : ℝ)) (fun z ↦ z ≠ 0) :=
    ⟨0,Eventually.of_forall fun z _ ↦ ⟨pole d z,rfl,by simp [pole]⟩⟩
  have h := (radial (by positivity) hm hv).mp (hi.drop_upper hb)
  rwa [Nat.floor_natCast,show Fintype.card ι + d + 1 - Fintype.card ι = d+1 by omega] at h

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
