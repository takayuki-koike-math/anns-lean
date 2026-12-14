module

public import ANNS.ChapterI.GardingFiltered
public import ANNS.ChapterI.GardingWindows

/-! # Chart energy and the exact sum of its differential terms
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

variable {K U : Set (Chart n)} {c : Chart n → ℂ} {F : Fin r → ℕ → Chart n → ℂ}

def chartEnergy (A : Coefficients n r (2*m)) (c : Chart n → ℂ) (f : Fin r → Chart n → ℂ) :=
  ∫ y, ∑ a, conj (c y * f a y) * (c y * applyOperator A (fun z b ↦ f b z) y a)

theorem chartEnergy_eq (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    {f : Fin r → Chart n → ℂ} (hf : ∀ a,ContDiff ℝ ∞ (f a)) :
    chartEnergy A c f = weightedEnergy A c f := by
  let g := fun a (z : FullIndex n r (2*m)) y ↦
    conj (c y * f a y) * (A z.1 y a z.2 * c y * diff (canonicalWord z.1.2) (f z.2) y)
  have hi (a z) : Integrable (g a z) volume :=
    test_integrable (hc.mul (hf a)).continuous
      (((hA _ _ _).mul hc).mul (diff_smooth_global _ (hf _))).continuous
      (Or.inl hcs.mul_right)
  calc
    _ = ∫ y,∑ a,∑ z,g a z y := by
      apply integral_congr_ae
      filter_upwards with y
      apply Finset.sum_congr rfl
      intro a _
      rw [← term_sum (A := A) c f a y,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      unfold term g
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun z _ ↦ hi a z))]
      apply Finset.sum_congr rfl
      intro a _
      exact integral_finsetSum _ (fun z _ ↦ hi a z)

theorem chartEnergy_congr {A' : Coefficients n r (2*m)} {f g : Fin r → Chart n → ℂ}
    (hs : tsupport c ⊆ U) (hU : IsOpen U) (hA : ∀ z,EqOn (A z) (A' z) U)
    (hf : ∀ b,EqOn (f b) (g b) U) :
    chartEnergy A c f = chartEnergy A' c g := by
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · apply Finset.sum_congr rfl
    intro a _
    rw [hf a hy,← term_sum (A := A) c f a y,← term_sum (A := A') c g a y]
    apply congrArg (conj (c y * g a y) * ·)
    apply Finset.sum_congr rfl
    intro z _
    rw [term,term,hA _ hy,diff_congr hU (hf z.2) _ hy]
  · simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport c from fun h ↦ hy (hs h))]

end ANNS.EllipticLocal
