module

public import ANNS.ChapterI.VariableIntervalPrimitive

/-! # Support bounds for primitives on the unit interval

A compact set in (0,1) admits strictly interior bounds. Below those bounds
the primitive vanishes; above them it equals the full integral. These facts
are used to prove that the corrected cylinder homotopy has compact support.
-/

@[expose] public section
noncomputable section
open Function Set MeasureTheory

namespace ANNS.ParameterPrimitive

theorem compact_interval_bounds {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo 0 1) :
    ∃ a b : ℝ,0 < a ∧ b < 1 ∧ K ⊆ Ioo a b := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1/3,2/3,by norm_num,by norm_num,by simp [he]⟩
  · obtain ⟨m,hm,hmmin⟩ := hK.exists_isLeast hne
    obtain ⟨M,hM,hMmax⟩ := hK.exists_isGreatest hne
    refine ⟨m/2,(M+1)/2,by linarith [(hsub hm).1],by linarith [(hsub hM).2],?_⟩
    intro x hx
    exact ⟨by linarith [hmmin hx,(hsub hm).1],by linarith [hMmax hx,(hsub hM).2]⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_zero_below {f : ℝ → F} {a b t : ℝ} (ha : 0 ≤ a) (ht : t ≤ a)
    (hf : support f ⊆ Ioo a b) : (∫ s in (0 : ℝ)..t,f s)=0 := by
  calc
    _ = ∫ _s in (0 : ℝ)..t,(0 : F) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hsa : s ≤ a := hs.2.trans (max_le ha ht)
      by_contra hn
      exact (not_lt_of_ge hsa) (hf hn).1
    _ = 0 := by simp

theorem integral_eq_unit_above {f : ℝ → F} {a b t : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (ht : b ≤ t) (hf : support f ⊆ Ioo a b) :
    (∫ s in (0 : ℝ)..t,f s)=∫ s in (0 : ℝ)..1,f s := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    (fun s hs ↦ ⟨lt_of_le_of_lt ha (hf hs).1,(hf hs).2.le.trans ht⟩),
    intervalIntegral.integral_eq_integral_of_support_subset
      (fun s hs ↦ ⟨lt_of_le_of_lt ha (hf hs).1,(hf hs).2.le.trans hb⟩)]

end ANNS.ParameterPrimitive
