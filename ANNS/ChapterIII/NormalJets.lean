module

public import ANNS.ChapterIII.NormalMultiplicity

/-! # ANNS III.2.62. The first non-identically-zero coefficient in the transverse variable -/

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

def slice (j : ι) (v : W ι) (z : ℂ) := v + z • vector j

def jet (f : W ι → ℂ) (j : ι) (n : ℕ) (v : W ι) : ℂ :=
  iteratedDeriv n (f ∘ slice j v) 0

def zeroJet (f : W ι → ℂ) (j : ι) (n : ℕ) : Prop :=
  ∀ᶠ v in 𝓝 (0 : W ι), v j = 0 → jet f j n v = 0

theorem zeroJet_zero (hf : AnalyticAt ℂ f 0) :
    zeroJet f j 0 ↔ axis j ∣ ofFun f hf := by
  simp only [zeroJet,jet,iteratedDeriv_zero,Function.comp_apply,slice,zero_smul,add_zero,
    axis_divides]

theorem zeroJet_succ (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ v in 𝓝 (0 : W ι), f v = v j * g v) (k : ℕ) :
    zeroJet f j (k+1) ↔ zeroJet g j k := by
  apply eventually_congr
  filter_upwards [hg.eventually_analyticAt,he.eventually_nhds] with v hv hh
  refine imp_congr_right fun hvj ↦ ?_
  have hs : AnalyticAt ℂ (slice j v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 : slice j v 0 = v := by simp [slice]
  have hc := hs.continuousAt.tendsto
  rw [h0] at hc
  have he' : f ∘ slice j v =ᶠ[𝓝 0] fun z ↦ z * (1 : ℂ) * (g ∘ slice j v) z := by
    filter_upwards [hc.eventually hh] with z hz
    rw [Function.comp_apply,hz]
    simp [slice,hvj,vector]
  rw [jet,jet,he'.iteratedDeriv_eq,deriv_mul_z (hv.comp_of_eq hs h0)]
  rw [mul_one,mul_eq_zero,or_iff_right (by exact_mod_cast Nat.succ_ne_zero k)]

theorem jet_criterion (hf : AnalyticAt ℂ f 0) :
    axis j ^ k ∣ ofFun f hf ↔ ∀ i < k, zeroJet f j i := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    by_cases h : axis j ∣ ofFun f hf
    · obtain ⟨g,hg,eh,he⟩ := axis_division hf h
      rw [eh,pow_succ',mul_dvd_mul_iff_left (axis_ne j),ih hg]
      constructor
      · intro h' i hi
        cases i with
        | zero => exact (zeroJet_zero hf).mpr h
        | succ i => exact (zeroJet_succ hg he i).mpr (h' _ (Nat.lt_of_succ_lt_succ hi))
      exact fun hz i hi ↦ (zeroJet_succ hg he i).mp (hz _ (Nat.succ_lt_succ hi))
    exact iff_of_false (fun hd ↦ h ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd))
      (fun he ↦ h ((zeroJet_zero hf).mp (he 0 (Nat.succ_pos _))))

theorem first_jet (hf : AnalyticAt ℂ f 0) :
    emultiplicity (axis j) (ofFun f hf) = k ↔
      (∀ i < k, zeroJet f j i) ∧ ¬ zeroJet f j k := by
  constructor
  · intro h
    have h₀ := (jet_criterion hf).mp (pow_dvd_iff_le_emultiplicity.mpr h.ge)
    refine ⟨h₀,fun he ↦ ?_⟩
    have hd : axis j ^ (k+1) ∣ ofFun f hf :=
      (jet_criterion hf).mpr fun i hi ↦
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h₀ i) (fun eq ↦ eq.symm ▸ he)
    exact lt_irrefl _ ((next_iff.mp (pow_dvd_iff_le_emultiplicity.mp hd)).trans_eq h)
  rintro ⟨h,h'⟩
  exact emultiplicity_eq_of_dvd_of_not_dvd ((jet_criterion hf).mpr h)
    fun hd ↦ h' ((jet_criterion hf).mp hd k (Nat.lt_succ_self _))

end ANNS.ChapterIII.VanishingOrder
