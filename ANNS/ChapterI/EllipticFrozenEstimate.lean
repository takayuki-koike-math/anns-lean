module

public import ANNS.ChapterI.EllipticFrozenSystem

/-! # ANNS I.8.29 — frozen-coefficient estimate for elliptic systems

A uniform estimate for the whole family of highest partial derivatives
of compactly supported vector functions in any dimension and order.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open LineDeriv

variable {n r m : ℕ}

theorem pi_le_sum (v : Fin r → ℂ) : ‖v‖ ≤ ∑ a,‖v a‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun a ↦ Finset.single_le_sum (f := fun b ↦ ‖v b‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)

theorem scaled_symbol_bound {A : Coefficients n r m} {x : Chart n}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ξ : Chart n) (v : Fin r → ℂ),
      ‖ξ‖ ^ m * ‖v‖ ≤ C * ‖symbol A x (realCovector ξ) v‖)
    (ξ : Chart n) (v : Fin r → ℂ) (α : MultiIndex n m) (b : Fin r) (w : ℂ) :
    ‖w * monomial α (realCovector ξ) * v b‖ ≤
      C * ∑ a, ‖w * symbol A x (realCovector ξ) v a‖ := by
  rw [mul_assoc,norm_mul,norm_mul]
  calc
    _ ≤ ‖w‖ * (‖ξ‖ ^ m * ‖v‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul (monomial_le α ξ) (norm_le_pi_norm _ b) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
    _ ≤ ‖w‖ * (C * ∑ a, ‖symbol A x (realCovector ξ) v a‖) := mul_le_mul_of_nonneg_left
      ((h ξ v).trans (mul_le_mul_of_nonneg_left (pi_le_sum _) hC)) (norm_nonneg _)
    _ = _ := by simp only [norm_mul,← Finset.mul_sum]; ring

theorem frozen_component {A : Coefficients n r m} {x : Chart n}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ξ : Chart n) (v : Fin r → ℂ),
      ‖ξ‖ ^ m * ‖v‖ ≤ C * ‖symbol A x (realCovector ξ) v‖)
    (f : Fin r → Cut n) (z : TopIndex n r m) :
    ‖jet z.1 (f z.2)‖ ≤ C * ∑ a, ‖frozen A x f a‖ := by
  have he : ∀ᵐ y ∂volume, ‖chartFourier n (jet z.1 (f z.2)) y‖ ≤
      C * ∑ a, ‖chartFourier n (frozen A x f a) y‖ := by
    filter_upwards [chartFourier_jet_ae z.1 (f z.2),
      sum_norm_representatives _ (frozen_fourier A x f)] with y hy hv
    rw [hy,hv]
    exact scaled_symbol_bound hC h _ (hat f y) z.1 z.2 _
  simpa only [LinearIsometry.norm_map] using l2_sum_bound _ _ hC he

def topNorm (m : ℕ) (f : Fin r → Cut n) : ℝ :=
  ∑ z : TopIndex n r m, ‖jet z.1 (f z.2)‖

theorem topNorm_nonneg (m : ℕ) (f : Fin r → Cut n) : 0 ≤ topNorm m f := by
  unfold topNorm
  positivity

theorem frozen_estimate {A : Coefficients n r m} {x : Chart n}
    (hm : 0 < m) (h : EllipticAt A x) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : Fin r → Cut n, topNorm m f ≤ D * ∑ a, ‖frozen A x f a‖ := by
  obtain ⟨C,hC,hb⟩ := homogeneous_bound hm h
  refine ⟨(Fintype.card (TopIndex n r m) : ℝ)*C+1,by positivity,fun f ↦ ?_⟩
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun z _ ↦ frozen_component hC.le hb f z))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end ANNS.EllipticLocal
