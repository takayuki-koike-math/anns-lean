module

public import ANNS.ChapterI.RellichTranslations
public import ANNS.ChapterI.ConcreteMollifiers

/-! # Mollifiers as compact families of L² tests

The uniform error follows from a modulus for translations. The L² vector
representing evaluation of the mollification varies continuously, even in
operator norm, on every compact chart carrier.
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

namespace ANNS.CompactSobolev
open EuclideanMollifiers ConcreteMollifiers PointwiseMollifiers L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mollify_error (u : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ v, ‖shift μ v u - u‖ ≤ C * ‖v‖) (k : ℕ) :
    ‖mollify μ (kernel E μ k) u - u‖ ≤ C * radius k := by
  let θ := kernel E μ k
  let ν := ProbabilityKernels.measure μ θ
  have hc : Continuous θ := (smooth E μ k).continuous
  have hn := nonneg E μ k
  let : IsProbabilityMeasure ν := ProbabilityKernels.probability μ θ
    (hc.integrable_of_hasCompactSupport (compact E μ k)) hn (mass E μ k)
  have he : (∫ v,shift μ v u - u ∂ν) = mollify μ θ u - u := by
    rw [integral_sub (shift_integrable_finite μ ν u) (integrable_const _),
      integral_const,probReal_univ,one_smul,mollify_eq_mean μ θ hc hn]
  rw [← he]
  have h : ∀ᵐ v ∂ν, ‖shift μ v u - u‖ ≤ C * radius k := by
    filter_upwards [ProbabilityKernels.ae_support μ θ hc.measurable] with v hv
    exact (ht v).trans (mul_le_mul_of_nonneg_left (support_bound E μ k v hv) hC)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (f := fun v ↦ shift μ v u - u) h

theorem reflected_mem (k : ℕ) : MemLp (fun y : E ↦ (kernel E μ k (-y) : ℂ)) 2 μ := by
  have hc : Continuous (fun y : E ↦ (kernel E μ k (-y) : ℂ)) :=
    Complex.continuous_ofReal.comp ((smooth E μ k).continuous.comp continuous_neg)
  apply hc.memLp_of_hasCompactSupport
  exact ((compact E μ k).comp_homeomorph (Homeomorph.neg E)).comp_left
    (g := Complex.ofReal) Complex.ofReal_zero

def mollifierTest (k : ℕ) (x : E) : Lp ℂ 2 μ :=
  shift μ x ((reflected_mem μ k).toLp _)

theorem mollifierTest_continuous (k : ℕ) : Continuous (mollifierTest μ k) :=
  shift_continuous μ _

theorem point_inner (k : ℕ) (u : Lp ℂ 2 μ) {f : E → ℂ} (hu : u =ᵐ[μ] f) (x : E) :
    point μ (kernel E μ k) f x = inner ℂ (mollifierTest μ k x) u := by
  rw [point_apply,← integral_sub_left_eq_self (fun y ↦ kernel E μ k y • f (x-y)) μ x,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shift_ae μ x ((reflected_mem μ k).toLp _),
    (measurePreserving_add_left μ (-x)).quasiMeasurePreserving.ae_eq_comp
      (reflected_mem μ k).coeFn_toLp,hu] with y hs hr hy
  have he : mollifierTest μ k x y = (kernel E μ k (-(-x+y)) : ℂ) := hs.trans hr
  rw [he,hy,sub_sub_cancel,neg_add_rev,neg_neg,RCLike.inner_apply]
  simp [sub_eq_add_neg,add_comm,Complex.real_smul,mul_comm]

theorem mollify_ae_inner (k : ℕ) (u : Lp ℂ 2 μ)
    {f : E → ℂ} (hu : u =ᵐ[μ] f) (hk : HasCompactSupport f) :
    (mollify μ (kernel E μ k) u : Lp ℂ 2 μ) =ᵐ[μ]
      fun x ↦ inner ℂ (mollifierTest μ k x) u := by
  have hf := (Lp.memLp u).ae_eq hu
  have ht : hf.toLp f = u := Lp.ext (hf.coeFn_toLp.trans hu.symm)
  have hh := mollify_eq_point μ (smooth E μ k).continuous (compact E μ k) hf hk
  rw [ht] at hh
  rw [hh]
  exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall (point_inner μ k u hu))

end ANNS.CompactSobolev
