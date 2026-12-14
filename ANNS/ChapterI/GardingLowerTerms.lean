module

public import ANNS.ChapterI.GardingBalanced

/-! # Every lower-order contribution tends to zero on the concentrating family
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

variable {K : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {c a : Chart n → ℂ}
    {p q : List (Fin n)}

theorem moved_small (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a)
    (hp : p.length ≤ m) (hq : q.length ≤ m) (hl : p.length+q.length < 2*m) :
    Tendsto (fun t ↦ movedTerm a p q (F t) (G t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t ↦ testPair (diff p.reverse (F t))
      (fun y ↦ a y * diff q (G t) y)) atTop (𝓝 0) := by
    have h₀ : ∀ᶠ t in atTop,∀ y ∉ K,diff p.reverse (F t) y = 0 ∨ a y * diff q (G t) y = 0 :=
      Eventually.of_forall fun t _ hy ↦ Or.inl (diff_outside (hs t) p.reverse hy)
    by_cases h : p.length < m
    · exact (hF.lower.small p.reverse (by rw [List.length_reverse]; omega)).pair
        ((hG.jet_bound hq).multiplier hK ha) h₀
    exact (hF.jet_bound (p := p.reverse) (by simpa only [List.length_reverse] using hp)).pair_small
      ((hG.lower.small q (by omega)).mul hK ha.continuous.continuousOn) h₀
  simpa only [movedTerm,mul_zero] using ht.const_mul ((-1:ℂ)^p.length)

theorem weighted_small (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (w : List (Fin n)) (hw : w.length < 2*m) :
    Tendsto (fun t ↦ weightedTerm a c w (F t) (G t)) atTop (𝓝 0) := by
  have h₁ : (w.take m).length ≤ m := by simp
  have h₂ : (w.drop m).length ≤ m := by rw [List.length_drop]; omega
  have h₃ : (w.take m).length + (w.drop m).length < 2*m := by
    rw [← List.length_append,List.take_append_drop]; exact hw
  have h := moved_small hK hF (hG.multiply hK hc) hs ha h₁ h₂ h₃
  simpa only [balancedTerm,sub_add_cancel,zero_add] using
    (balanced_limit hK hF hG hs ha hc w hw.le).add h

end ANNS.EllipticLocal
