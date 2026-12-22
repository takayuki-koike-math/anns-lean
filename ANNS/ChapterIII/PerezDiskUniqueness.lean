module

public import ANNS.ChapterIII.PerezInverseUniform
public import Mathlib.Analysis.Complex.Schwarz

/-! # ANNS III.3.23(i). Uniqueness in the inverted coordinate -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {f g : ℂ → ℂ}

private theorem factor_disk
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (ig : InjOn g (ball 0 1)) (h0 : f 0 = g 0)
    (hs : f '' ball 0 1 ⊆ g '' ball 0 1) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (ball 0 1) ∧ p 0 = 0 ∧
      MapsTo p (ball 0 1) (closedBall (p 0) 1) ∧ EqOn (g ∘ p) f (ball 0 1) ∧
      deriv g 0 * deriv p 0 = deriv f 0 ∧ ‖deriv f 0‖ ≤ ‖deriv g 0‖ := by
  have hm : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let p := Function.invFunOn g (ball 0 1) ∘ f
  have inv := ig.leftInvOn_invFunOn
  have hp : p 0 = 0 := by
    simp only [p, Function.comp_apply, h0]
    exact inv hm
  have lift (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) :
      p x ∈ ball (0 : ℂ) 1 ∧ g (p x) = f x ∧ DifferentiableAt ℂ p x := by
    obtain ⟨y,hy,he⟩ := hs (mem_image_of_mem f hx)
    have hi := Uniformization.analytic_inverse isOpen_ball hg ig inv hy
    rw [he] at hi
    have hpx : p x = y := by
      simp only [p, Function.comp_apply, ← he]
      exact inv hy
    rw [hpx]
    exact ⟨hy,he,hi.differentiableAt.comp x (hf _ hx).differentiableAt⟩
  have hd : DifferentiableOn ℂ p (ball 0 1) :=
    fun x hx => (lift x hx).2.2.differentiableWithinAt
  have hb : MapsTo p (ball 0 1) (closedBall (p 0) 1) := by
    rw [hp]
    exact fun x hx => ball_subset_closedBall (lift x hx).1
  have he : EqOn (g ∘ p) f (ball 0 1) := fun x hx => (lift x hx).2.1
  have hc := (hg _ (lift 0 hm).1).differentiableAt.hasDerivAt.comp 0
    (lift 0 hm).2.2.hasDerivAt
  have hc' : HasDerivAt f _ 0 := hc.congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hm).mono fun _ hx => (he hx).symm)
  have eq := hc'.deriv.symm
  rw [hp] at eq
  refine ⟨p,hd,hp,hb,he,eq,?_⟩
  rw [← eq, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Complex.norm_deriv_le_one_of_mapsTo_ball hd hb zero_lt_one)

/-- Two univalent disk maps with the same image, center and positive real
normalization agree. The two derivative lengths need not be given equal. -/
theorem normalized_disk_unique
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (if' : InjOn f (ball 0 1)) (ig : InjOn g (ball 0 1)) (h0 : f 0 = g 0)
    (hs : f '' ball 0 1 = g '' ball 0 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (da : deriv f 0 = (a : ℂ)) (db : deriv g 0 = (b : ℂ)) :
    EqOn f g (ball 0 1) := by
  obtain ⟨p,hd,hp,hm,he,eq,h₁⟩ := factor_disk hf hg ig h0 hs.le
  obtain ⟨_,_,_,_,_,_,h₂⟩ := factor_disk hg hf if' h0.symm hs.ge
  have hab := le_antisymm h₁ h₂
  rw [da,db,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos ha,abs_of_pos hb] at hab
  have one : deriv p 0 = 1 := by
    rw [da,db,hab] at eq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') (eq.trans (mul_one _).symm)
  have h : dslope p 0 0 = 1 := by rw [dslope_same,one]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm
    (mem_ball_self zero_lt_one) (by rw [h,norm_one,div_one])
  intro x hx
  have hx' : p x = x := by simpa [hp,one] using haff hx
  exact (he hx).symm.trans (congrArg g hx')

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
