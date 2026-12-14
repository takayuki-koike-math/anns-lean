module

public import ANNS.ChapterI.EllipticWeakFirstTests
public import ANNS.ChapterI.EllipticWeakCommutator
public import ANNS.ChapterI.EllipticDualEstimate

/-! # The top term of an adjoint equation after cutting off one difference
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
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ} {k l : ℕ}


theorem weak_top_scalar (hU : IsOpen U) (i : Fin n) (hF : ∀ t,ContDiff ℝ ∞ (F t))
    (hf : LocallyNull U F) (hG : TestFamily m G) {c : Chart n → ℂ}
    (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c) (hs : tsupport c ⊆ U)
    {a : Chart n → ℂ} (ha : ContDiff ℝ ∞ a) (z : JetIndex n m) :
    Tendsto (fun t ↦
      testPair (fun y ↦ conj (a y) * delta i F t y)
        (diff (canonicalWord z.2) (fun y ↦ c y * G t y)) -
      (if z.1 = Fin.last m then
        testPair (fun y ↦ conj (c y) * delta i F t y)
          (fun y ↦ a y * diff (canonicalWord z.2) (G t) y) else 0)) atTop (𝓝 0) := by
  let w := canonicalWord z.2
  have hw : w.length = z.1.val := canonicalWord_length _
  by_cases he : z.1 = Fin.last m
  · have h₁ := first_pair hU i hF hf hs hcs
      ((hG.first_commutator w (by rw [hw,he]; rfl) hc).mul ha)
    refine h₁.congr' (Eventually.of_forall fun t ↦ ?_)
    let v := diff w (fun y ↦ c y * G t y)
    let u := diff w (G t)
    have hv : ContDiff ℝ ∞ v := diff_smooth_global _ (hc.mul (hG.smooth t))
    have hu := diff_smooth_global w (hG.smooth t)
    have hvc : HasCompactSupport v := hcs.of_isClosed_subset (isClosed_tsupport _)
      ((diff_support w _).trans tsupport_mul_subset_left)
    simp only [he,ite_true,← testPair_mul]
    have hh := testPair_sub (F := delta i F t)
      (G := fun y ↦ a y * v y) (H := fun y ↦ c y * (a y * u y))
      (quotients_smooth hF [i] t).continuous (ha.mul hv).continuous
      (hc.mul (ha.mul hu)).continuous (Or.inr ⟨hvc.mul_left,hcs.mul_right⟩)
    refine Eq.trans ?_ hh.symm
    apply congrArg (testPair _)
    funext y
    dsimp [v,u]
    ring
  · have hl : w.length < m := by
      rw [hw]
      exact (Fin.lt_last_iff_ne_last.mpr he)
    have h₁ := first_pair hU i hF hf hs hcs ((hG.first_lower w hl hc hcs).mul ha)
    simpa only [he,ite_false,sub_zero,← testPair_mul] using h₁

def weakLeading (A : Coefficients n r m) (F ψ : Fin r → Chart n → ℂ)
    (a : Fin r) (z : FullIndex n r m) : ℂ :=
  if z.1.1 = Fin.last m then
    testPair (F a) (fun y ↦ A z.1 y a z.2 * diff (canonicalWord z.1.2) (ψ z.2) y)
  else 0

theorem weakLeading_sum (A : Coefficients n r m) (F ψ : Fin r → Chart n → ℂ) :
    (∑ a, ∑ z,weakLeading A F ψ a z) = testTop A F ψ := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,weakLeading,entry]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp only [ite_true]
    rfl
  · intro j _ hj
    simp [hj]
  · simp

end ANNS.EllipticLocal
