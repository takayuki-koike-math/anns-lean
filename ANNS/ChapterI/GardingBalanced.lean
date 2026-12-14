module

public import ANNS.ChapterI.GardingCommutator

/-! # Balancing a derivative word of length at most twice the energy order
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

def movedTerm (a : Chart n → ℂ) (p q : List (Fin n)) (f g : Chart n → ℂ) :=
  (-1 : ℂ)^p.length * testPair (diff p.reverse f) (fun y ↦ a y * diff q g y)

def balancedTerm (m : ℕ) (a : Chart n → ℂ) (w : List (Fin n)) (f g : Chart n → ℂ) :=
  movedTerm a (w.take m) (w.drop m) f g

def weightedTerm (a c : Chart n → ℂ) (w : List (Fin n)) (f g : Chart n → ℂ) :=
  testPair f (fun y ↦ a y * c y * diff w g y)

theorem moved_limit (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hp : p.length ≤ m) (hq : q.length ≤ m) :
    Tendsto (fun t ↦ weightedTerm a c (p++q) (F t) (G t) -
      movedTerm a p q (F t) (fun y ↦ c y * G t y)) atTop (𝓝 0) := by
  have hp' : p.reverse.length ≤ m := by rwa [List.length_reverse]
  have h₁ := shift_coefficient hK hF hG hs (ha.mul hc) hp' hq
  have h₂ := shift_weight hK hF hG hs ha hc hp' hq
  have ht := ((h₁.sub h₂).const_mul ((-1:ℂ)^p.length))
  rw [sub_zero,mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only [weightedTerm,movedTerm]
  rw [diff_append,testPair_mul (F t) (fun y ↦ a y * c y) _,testPair_word p (f := fun y ↦ conj (a y * c y) * F t y)
    ((Complex.conjCLE.contDiff.comp (ha.mul hc)).mul (hF.smooth t))
    (diff_smooth_global q (hG.smooth t))
    ((show HasCompactSupport (F t) from hK.of_isClosed_subset (isClosed_tsupport _) (hs t)).mul_left)]
  ring

theorem balanced_limit (hK : IsCompact K) (hF : LowerFamily K m F) (hG : LowerFamily K m G)
    (hs : ∀ t,tsupport (F t) ⊆ K) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (w : List (Fin n)) (hw : w.length ≤ 2*m) :
    Tendsto (fun t ↦ weightedTerm a c w (F t) (G t) -
      balancedTerm m a w (F t) (fun y ↦ c y * G t y)) atTop (𝓝 0) := by
  have h₁ : (w.take m).length ≤ m := by simp
  have h₂ : (w.drop m).length ≤ m := by rw [List.length_drop]; omega
  simpa only [List.take_append_drop,balancedTerm] using moved_limit hK hF hG hs ha hc h₁ h₂

end ANNS.EllipticLocal
