module

public import ANNS.ChapterIII.ChargeWithDeficit
public import ANNS.ChapterIII.MixedMetricCauchy

/-! # ANNS III.2.113. The pointwise cost with the original denominator, independent of the approximating metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

set_option maxRecDepth 4096

variable {F : Mat n}

variable {ε δ r : ℝ} {a : ℂ}

def chargeError (F R : Mat n) (a : ℂ) (q : ℕ) (δ : ℝ) (v : Alg n) : ℝ :=
  (a * metricGram F (lineOperator F R v) v).re + ((q:ℝ)*δ) * (a * metricGram F v v).re

theorem charge_dominates (hf : F.PosDef) (he : (F - G).PosSemidef)
    (ha : 0 < a) (hd : 0 ≤ δ) (h : (R - ((ε-δ:ℝ):ℂ) • G).PosSemidef)
    (hv : ofType n (q+1) v) :
    a.re * (ε * (metricGram F (lineOperator F G v) v).re) ≤
      chargeError F R a (q+1) δ v := by
  have ht := mul_le_mul_of_nonneg_left (compensate_charge hf (compensate he hd h) hv)
    (Complex.pos_iff.mp ha).1.le
  unfold chargeError
  simp only [Complex.mul_re, (Complex.pos_iff.mp ha).2.symm,zero_mul,sub_zero]
  linarith only [ht]

theorem chargeError_nonneg (hg : G.PosDef) (hf : F.PosDef) (he : (F - G).PosSemidef)
    (ha : 0 < a) (hε : 0 < ε) (hd : 0 ≤ δ) (h : (R - ((ε-δ:ℝ):ℂ) • G).PosSemidef)
    (hv : ofType n (q+1) v) : 0 ≤ chargeError F R a (q+1) δ v :=
  (mul_nonneg (Complex.pos_iff.mp ha).1.le (mul_nonneg hε.le
    (Complex.nonneg_iff.mp (line_energy_pos hf hg.posSemidef hv)).1)).trans
      (charge_dominates hf he ha hd h hv)

theorem compensated_cauchy (hg : G.PosDef) (hf : F.PosDef) (he : (F - G).PosSemidef)
    (hr : 0 < r) (hdet : (r:ℂ) * G.det = F.det)
    (ha : 0 < a) (hε : 0 < ε) (hd : 0 ≤ δ) (h : (R - ((ε-δ:ℝ):ℂ) • G).PosSemidef)
    (hv : ofType n (q+1) v) (u : Alg n) :
    ‖a * metricGram F v u‖ ^ 2 ≤
      (a * metricGram G u u).re / (((q+1:ℕ):ℝ)*ε) / r * chargeError F R a (q+1) δ v := by
  have ha' := (Complex.pos_iff.mp ha).1
  have hc := mul_le_mul_of_nonneg_left (mixed_cauchy hg hf he hr hdet hv u)
    (show 0 ≤ a.re^2 * ε by positivity)
  have ht := mul_le_mul_of_nonneg_left (charge_dominates hf he ha hd h hv)
    (mul_nonneg ha'.le (Complex.nonneg_iff.mp (metricGram_nonneg hg u)).1)
  have har : (a.re:ℂ) = a := Complex.ext rfl (Complex.pos_iff.mp ha).2
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,div_mul_eq_mul_div,le_div_iff₀ (by positivity),norm_mul]
  have hn : ‖a‖ = a.re := by
    nth_rw 1 [← har]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
  rw [hn,Complex.mul_re,← (Complex.pos_iff.mp ha).2,zero_mul,sub_zero]
  linarith only [ht,hc]

end ANNS.ChapterIII.Bidegree.FiberHodge
