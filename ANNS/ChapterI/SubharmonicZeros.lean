module

public import ANNS.ChapterI.SubharmonicDivisor

/-! # ANNS (58) — finite sums over the zero divisor on a compact set
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open scoped ENat

variable {f : ℂ → ℂ} {U K : Set ℂ} {p : ℂ}

theorem zeros_finite (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hK : IsCompact K) (hs : K ⊆ U) :
    {z | z ∈ K ∧ f z = 0}.Finite := by
  have hd := hf.preimage_zero_mem_codiscreteWithin hn hp hU
  apply (hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hs hd)).subset
  exact fun z hz ↦ ⟨hz.1,fun h ↦ h hz.2⟩

def sumDirac (f φ : ℂ → ℂ) : ℂ := ∑' x,(multiplicity f x : ℂ) * φ x

theorem dirac_compact (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hK : IsCompact K) (hs : K ⊆ U)
    {φ : ℂ → ℂ} (hφ : support φ ⊆ K) :
    sumDirac f φ = ∑ x ∈ (zeros_finite hf hU hp hn hK hs).toFinset,
        (multiplicity f x : ℂ) * φ x := by
  apply tsum_eq_sum
  intro z hz
  by_cases he : φ z = 0
  · rw [he,mul_zero]
  have hzK : z ∈ K := hφ he
  have hne : f z ≠ 0 := fun h ↦ hz ((zeros_finite hf hU hp hn hK hs).mem_toFinset.mpr ⟨hzK,h⟩)
  simp [multiplicity,((hf z (hs hzK)).analyticOrderAt_eq_zero).mpr hne]

theorem multiplicity_positive (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) {z : ℂ} (hz : z ∈ U) :
    0 < multiplicity f z ↔ f z = 0 := by
  have h : (multiplicity f z : ℕ∞) = analyticOrderAt f z :=
    ENat.natCast_toNat (finite_order hf hU.isPreconnected hp hn hz)
  rw [Nat.pos_iff_ne_zero,← Nat.cast_ne_zero (R := ℕ∞),h,
    ne_eq,(hf z hz).analyticOrderAt_eq_zero,not_not]

end ANNS.OneVariable
