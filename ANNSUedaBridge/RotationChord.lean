module

public import ANNSUedaBridge.RotationStrip

/-! # ANNS V.3.6. Convexity of the horizontal maximum and matching at a seam. -/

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

theorem chord (ha : Height S a) (hc : Height S c) (hb : b ∈ Icc a c) (ht : a < c) :
    (c-a)*peak g b ≤ (c-b)*peak g a + (b-a)*peak g c := by
  obtain ⟨z,hz,he⟩ := peak_at h.cont (show Height S b from
    ⟨ha.1.trans_le hb.1,hb.2.trans_lt hc.2⟩)
  let m := (peak g c - peak g a)/(c - a)
  have hm : m*(c-a) = peak g c - peak g a := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  have hie := h.max ha hc (show z.im ∈ Icc a c by rwa [level hz])
    (show peak g a - m*a ≤ peak g a - m*a from le_rfl) (by linarith)
  rw [he,level hz] at hie
  linarith only [mul_le_mul_of_nonneg_right hie (sub_pos.mpr ht).le,
    congrArg (fun t : ℝ => (b-a)*t) hm]

def Seam (S : Data) (g k : ℂ → ℝ) : Prop :=
  ∀ z ∈ S.strip, S.τ + z ∈ S.strip → g (S.τ + z) = k z

theorem seam (hk : Good S k) (ht : Seam S g k)
    (ha : Height S a) (hb : Height S (S.τ.im + a)) :
    peak g (S.τ.im + a) = peak k a := by
  apply le_antisymm
  · obtain ⟨z,hz,he⟩ := peak_at h.cont hb
    have e : (z-S.τ).im = a := by rw [Complex.sub_im,level hz]; ring
    have hq : z - S.τ ∈ S.strip := by change Height S _; rwa [e]
    have hu := ht _ hq (by rw [add_sub_cancel]; exact band hb hb hz.2)
    rw [add_sub_cancel] at hu
    rw [← he,hu]
    exact le_peak hk.cont hk.per ha e
  · obtain ⟨z,hz,he⟩ := peak_at hk.cont ha
    have e : (S.τ+z).im = S.τ.im+a := by rw [Complex.add_im,level hz]
    have hq : S.τ+z ∈ S.strip := by change Height S _; rwa [e]
    rw [← he,← ht _ (band ha ha hz.2) hq]
    exact le_peak h.cont h.per hb e

end Good
end Horizontal

end
end ANNS.ChapterIV.Suspension
