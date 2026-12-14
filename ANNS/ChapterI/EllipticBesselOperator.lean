module

public import ANNS.ChapterI.EllipticDifferenceMoments
public import ANNS.ChapterI.EllipticFrequencyCutoff
public import ANNS.ChapterI.GardingParts

/-! # The differential Bessel operator on smooth Euclidean tests

Normalize by the Fourier convention so its multiplier is exactly 1 + |ξ|².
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


def besselStep (f : Chart n → ℂ) : Chart n → ℂ :=
  fun y ↦ f y + (angularUnit^2)⁻¹ * ∑ i : Fin n,diff [i,i] f y

def besselPower : ℕ → (Chart n → ℂ) → Chart n → ℂ
  | 0, f => f
  | k+1, f => besselStep (besselPower k f)

theorem bessel_smooth {U : Set (Chart n)} (hU : IsOpen U) {f : Chart n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ContDiffOn ℝ ∞ (besselPower k f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact ih.add (contDiffOn_const.mul
      (ContDiffOn.sum fun i _ ↦ diff_smooth hU ih [i,i]))

theorem bessel_support (k : ℕ) (f : Chart n → ℂ) : tsupport (besselPower k f) ⊆ tsupport f := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    refine Subset.trans ?_ ih
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    apply hy
    have hz (i : Fin n) : diff [i,i] (besselPower k f) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hn (diff_support _ _ h))
    simp only [besselPower,besselStep,image_eq_zero_of_notMem_tsupport hn,hz,
      Finset.sum_const_zero,mul_zero,add_zero]

def besselCut (k : ℕ) (f : Cut n) : Cut n :=
  ⟨ofContDiff _ _ (besselPower k f.val.val)
    (contDiffOn_univ.mp (bessel_smooth isOpen_univ (smooth _ _ f.val).contDiffOn k)),
    f.property.of_isClosed_subset (isClosed_tsupport _) (bessel_support k _)⟩

theorem lift_word (w : List (Fin n)) (f : Cut n) :
    liftTest (wordCut w f) = schwartzWord (w.map (directions n)) (liftTest f) := by
  ext y : 1
  rw [lift_derivative,schwartzWord_coe]
  rfl

theorem fourier_wordCut (w : List (Fin n)) (f : Cut n) (y : Euclidean n) :
    𝓕 (liftTest (wordCut w f)) y = derivativeWord w y * 𝓕 (liftTest f) y := by
  rw [lift_word,word_fourier]
  have he : (fun i ↦ angularUnit * (inner ℝ y (directions n i) : ℂ)) =
      (fun i ↦ angularUnit * (y i : ℂ)) := by
    funext i
    rw [real_inner_comm,direction_inner]
  rw [he]
  rfl

theorem fourier_bessel (k : ℕ) (f : Cut n) (y : Euclidean n) :
    𝓕 (liftTest (besselCut k f)) y =
      (((1+‖y‖^2)^k : ℝ) : ℂ) * 𝓕 (liftTest f) y := by
  induction k with
  | zero => simp only [pow_zero,Complex.ofReal_one,one_mul]; rfl
  | succ k ih =>
    let g := besselCut k f
    have he : liftTest (besselCut (k+1) f) = liftTest g +
        (angularUnit^2)⁻¹ • ∑ i : Fin n,liftTest (wordCut [i,i] g) := by
      ext z : 1
      simp only [add_apply,smul_apply,sum_apply,smul_eq_mul]
      rfl
    rw [he,FourierTransform.fourier_add,FourierTransform.fourier_smul,
      FourierTransform.fourier_sum,add_apply,smul_apply,sum_apply,smul_eq_mul,
      pow_succ' _ k,Complex.ofReal_mul,frequency_weight_step,mul_assoc,← ih]
    simp only [fourier_wordCut,Finset.mul_sum,add_mul,one_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [derivativeWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,g]
    have := angularUnit_ne
    field_simp

end ANNS.EllipticLocal
