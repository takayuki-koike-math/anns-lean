module

public import ANNS.ChapterI.EllipticMeshSymbol
public import ANNS.ChapterI.EllipticFourierFatou

/-! # All L² Fourier moments from finite differences

Use a product of coordinate symbols for each word. The weight induction expands the square of the Euclidean norm as a sum over coordinate directions.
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {n : ℕ}

abbrev L2Frequency (n : ℕ) := Lp ℂ 2 (volume : Measure (Euclidean n))

theorem derivativeWord_mem (f : ℕ → Cut n) {u : L2Chart n}
    (ht : Tendsto (fun t ↦ jet (zeroIndex n) (f t)) atTop (𝓝 u))
    (hc : ControlledDifferences (fun t ↦ (f t).val.val))
    (w : List (Fin n)) : MemLp (fun y ↦ derivativeWord w y * chartFourier n u y) 2 volume := by
  let v := fun t ↦ chartFourier n (differenceWord w t (jet (zeroIndex n) (f t)))
  refine memLp_multiplier_of_frequent (a := symbolWord w) (v := v)
    (((chartFourier n).continuous.tendsto _).comp ht) ?_ (symbolWord_limit w)
    (derivativeWord_continuous w).aestronglyMeasurable ?_
  · intro t
    obtain ⟨g,hg,he⟩ := differenceWord_test w t (f t)
    unfold v
    rw [← hg]
    filter_upwards [fourier_value g,fourier_value (f t)] with y hy hx
    exact hy.trans ((he y).trans (congrArg _ hx.symm))
  · simpa only [v,LinearIsometry.norm_map] using
      hc.bounded (u := fun t ↦ jet (zeroIndex n) (f t)) (fun t ↦ jet_value _) w

theorem frequency_weight_step (y : Euclidean n) :
    ((1+‖y‖^2 : ℝ) : ℂ) = 1 + ∑ i : Fin n,(y i : ℂ)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem bessel_moments (v : L2Frequency n)
    (h : ∀ w,MemLp (fun y ↦ derivativeWord w y * v y) 2 volume)
    (k : ℕ) (w : List (Fin n)) :
    MemLp (fun y ↦ (((1+‖y‖^2)^k : ℝ) : ℂ) * (derivativeWord w y * v y)) 2 volume := by
  induction k generalizing w with
  | zero => simpa using h w
  | succ k ih =>
    have hn : angularUnit ≠ 0 := by
      unfold angularUnit
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hi := memLp_finsetSum' Finset.univ (fun i _ ↦
      (ih (i::i::w)).const_mul ((angularUnit^2)⁻¹))
    apply ((ih w).add hi).ae_eq
    filter_upwards with y
    rw [Pi.add_apply,Finset.sum_apply,pow_succ _ k,Complex.ofReal_mul,frequency_weight_step]
    simp only [mul_add,mul_one,add_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [derivativeWord,List.map_cons,List.prod_cons]
    field_simp

end ANNS.EllipticLocal
