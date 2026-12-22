module

public import ANNSUedaBridge.RotationChord

/-! # ANNS V.3.6. Discrete convexity using only two overlaps of (309). -/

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
open ANNS.OneVariable InnerProductSpace MeasureTheory Metric Real
open Plurisubharmonic
namespace Horizontal
variable {U : Set ℂ} {g : ℂ → ℝ} {x z : ℂ} {a b c m ε : ℝ}
variable {S : Data}
namespace Good
variable (h : Good S g) {k l : ℂ → ℝ}
include h

/-- A short overlap suffices. The two heights at the lower seam are 0 and Im τ/8.
This avoids continuing a punctured leaf along an infinite orbit. -/
theorem discrete (hk : Good S k) (hl : Good S l)
    (he : Seam S g k) (hf : Seam S k l) :
    peak k 0 - peak g 0 ≤ peak l 0 - peak k 0 := by
  let t := S.τ.im
  have ht : 0 < t := S.upper
  have h₀ : Height S 0 := by unfold Height; change -t/4 < 0 ∧ 0 < 5*t/4; constructor <;> linarith
  have h₁ : Height S (t/8) := by unfold Height; change -t/4 < _ ∧ _ < 5*t/4; constructor <;> linarith
  have h₂ : Height S t := by unfold Height; change -t/4 < _ ∧ _ < 5*t/4; constructor <;> linarith
  have h₃ : Height S (t + t/8) := by
    unfold Height; change -t/4 < _ ∧ _ < 5*t/4; constructor <;> linarith
  have hs₁ : peak g t = peak k 0 := by
    simpa only [add_zero] using h.seam hk he h₀ (by rwa [add_zero])
  have hs₂ : peak k t = peak l 0 := by
    simpa only [add_zero] using hk.seam hl hf h₀ (by rwa [add_zero])
  have hs₃ : peak g (t+t/8) = peak k (t/8) := h.seam hk he h₁ h₃
  have hb : t/8 ∈ Icc (0:ℝ) t := by constructor <;> linarith
  have a := h.chord h₀ h₂ hb ht
  have b := hk.chord h₀ h₂ hb ht
  have c := h.chord h₁ h₃ (show t ∈ Icc (t/8) (t+t/8) by constructor <;> linarith)
    (by linarith)
  rw [hs₁] at a
  rw [hs₂] at b
  rw [hs₁,hs₃] at c
  exact le_of_mul_le_mul_left (by linarith only [a,b,c]) ht

end Good
end Horizontal

end
end ANNS.ChapterIV.Suspension
