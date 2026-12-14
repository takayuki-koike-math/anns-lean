module

public import ANNS.ChapterI.EllipticForcedWindow

/-! # Removing an L² potential by transposing the Bessel operator on compact tests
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


variable {f g : Chart n → ℂ}

theorem bessel_expand (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport f ∨ HasCompactSupport g) :
    testPair f (besselStep g) = testPair f g +
      (angularUnit^2)⁻¹ * ∑ i,testPair f (diff [i,i] g) := by
  have hi {v : Chart n → ℂ} (hv : ContDiff ℝ ∞ v) (h : tsupport v ⊆ tsupport g) :
      Integrable (fun y ↦ conj (f y) * v y) volume := by
    apply ((Complex.conjCLE.continuous.comp hf.continuous).mul hv.continuous).integrable_of_hasCompactSupport
    rcases hs with h'|h'
    · exact (h'.comp_left (g := conj) (by simp)).mul_right
    · exact HasCompactSupport.mul_left (show HasCompactSupport v from
        h'.of_isClosed_subset (isClosed_tsupport _) h)
  have hi' (i : Fin n) := hi (diff_smooth_global [i,i] hg) (diff_support _ _)
  let a := (angularUnit^2)⁻¹
  have he : (fun y ↦ conj (f y) * besselStep g y) =
      fun y ↦ conj (f y) * g y + a * ∑ i : Fin n,conj (f y) * diff [i,i] g y := by
    funext y
    rw [besselStep,mul_add,← Finset.mul_sum,mul_left_comm]
  unfold testPair
  rw [he,integral_add (hi hg Subset.rfl)
    ((integrable_finsetSum _ (fun i _ ↦ hi' i)).const_mul a),
    integral_const_mul,integral_finsetSum _ (fun i _ ↦ hi' i)]

theorem bessel_step_adjoint (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) :
    testPair f (besselStep g) = testPair (besselStep f) g := by
  have ha : conj ((angularUnit^2)⁻¹) = (angularUnit^2)⁻¹ := by
    have h : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
    simp [angularUnit,mul_pow,h]
  rw [bessel_expand hf hg (Or.inr hs),← testPair_flip g (besselStep f),
    bessel_expand hg hf (Or.inl hs),map_add,map_mul,ha,testPair_flip,map_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [testPair_word [i,i] hg hf hs]
  simp [testPair_flip]

theorem bessel_step_power (f : Chart n → ℂ) (k : ℕ) :
    besselPower k (besselStep f) = besselPower (k+1) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [besselPower,ih]
    rfl

theorem bessel_adjoint (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (k : ℕ) :
    testPair f (besselPower k g) = testPair (besselPower k f) g := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h1 := contDiffOn_univ.mp (bessel_smooth isOpen_univ hg.contDiffOn k)
    have h2 : ContDiff ℝ ∞ (besselStep f) :=
      contDiffOn_univ.mp (bessel_smooth isOpen_univ hf.contDiffOn 1)
    rw [besselPower,bessel_step_adjoint hf h1
      (hs.of_isClosed_subset (isClosed_tsupport _) (bessel_support _ _)),ih h2,bessel_step_power]

end ANNS.EllipticLocal
