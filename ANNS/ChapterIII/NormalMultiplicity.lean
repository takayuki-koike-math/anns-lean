module

public import ANNS.ChapterIII.HyperplaneTaylor

/-! # ANNS III.2.62. Normal order is the least exponent of the chosen coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

theorem axis_power (hP : HasFPowerSeriesAt f P 0) :
    axis j ^ k ∣ ofFun f hP.analyticAt ↔
      ∀ α : ι → ℕ, α j < k → coefficients P α = 0 := by
  induction k generalizing f P with
  | zero => simp
  | succ k ih =>
    by_cases h : axis j ∣ ofFun f hP.analyticAt
    · obtain ⟨g,hg,hf,he⟩ := axis_division hP.analyticAt h
      obtain ⟨Q,hQ⟩ := hg
      rw [hf,pow_succ',mul_dvd_mul_iff_left (axis_ne j),ih hQ]
      constructor
      · intro hz α ha
        by_cases hα : α j = 0
        · exact mul_zero_coefficient hP hQ he hα
        obtain ⟨β,rfl⟩ := decr hα
        rw [mul_coefficient hP hQ he]
        apply hz
        simpa [bump,add_comm] using ha
      intro hz β hb
      rw [← mul_coefficient hP hQ he]
      exact hz _ (by simpa [bump,add_comm] using hb)
    exact iff_of_false (fun he ↦ h ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans he))
      (fun he ↦ h ((hyperplane_iff hP).mpr fun α hα ↦ he α (by omega)))

def normalOrder (j : ι) (c : (ι → ℕ) → ℂ) : ℕ∞ :=
  ⨅ α, ⨅ (_ : c α ≠ 0), (α j : ℕ∞)

theorem normal_order (j : ι) (hP : HasFPowerSeriesAt f P 0) :
    emultiplicity (axis j) (ofFun f hP.analyticAt) = normalOrder j (coefficients P) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [← pow_dvd_iff_le_emultiplicity,axis_power hP]
  simp only [normalOrder,le_iInf_iff,Nat.cast_le]
  exact ⟨fun h α hn ↦ le_of_not_gt fun hlt ↦ hn (h α hlt),
    fun h α hlt ↦ by_contra fun hn ↦ not_le.mpr hlt (h α hn)⟩

omit [Fintype ι] in
theorem normal_min {c : (ι → ℕ) → ℂ} (h : normalOrder j c = k) :
    ∃ α : ι → ℕ, c α ≠ 0 ∧ α j = k ∧ ∀ β, c β ≠ 0 → k ≤ β j := by
  have hl (β : ι → ℕ) (hn : c β ≠ 0) : k ≤ β j := by
    rw [← Nat.cast_le (α := ℕ∞)]
    exact h.ge.trans (iInf₂_le β hn)
  by_contra he
  have hle : ((k+1 : ℕ) : ℕ∞) ≤ normalOrder j c := by
    refine le_iInf₂ fun α hn ↦ Nat.cast_le.mpr ?_
    exact lt_of_le_of_ne (hl α hn) fun ha ↦ he ⟨α,hn,ha.symm,hl⟩
  exact lt_irrefl _ ((next_iff.mp hle).trans_eq h)

end ANNS.ChapterIII.VanishingOrder
