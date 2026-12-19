module

public import ANNS.ChapterIII.LineChargeScalar

/-! # ANNS III.2.113. Compensating a negative curvature error on a larger base metric -/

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

variable {ε δ : ℝ}

theorem compensate (he : (F - G).PosSemidef) (hd : 0 ≤ δ)
    (h : (R - ((ε-δ:ℝ):ℂ) • G).PosSemidef) :
    (R + (δ:ℂ) • F - (ε:ℂ) • G).PosSemidef := by
  have hz := h.add (he.smul (show (0:ℂ) ≤ (δ:ℂ) from Complex.nonneg_iff.mpr ⟨hd,rfl⟩))
  rw [Complex.ofReal_sub,sub_smul,smul_sub] at hz
  convert hz using 1
  abel

theorem compensate_charge (hf : F.PosDef)
    (h : (R + (δ:ℂ) • F - (ε:ℂ) • G).PosSemidef)
    (hv : ofType n (q+1) v) :
    ε * (metricGram F (lineOperator F G v) v).re ≤
      (metricGram F (lineOperator F R v) v).re +
        (((q+1:ℕ):ℝ)*δ) * (metricGram F v v).re := by
  have ht := line_energy_pos hf h hv
  rw [line_linear,line_scalar hf hv,metricGram,map_sub,map_add,map_smul,map_smul,
    map_smul,gram_sub,gram_add,gram_smul,gram_smul,gram_smul,← Complex.ofReal_natCast] at ht
  have hh := (Complex.nonneg_iff.mp ht).1
  simp only [Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] at hh
  unfold metricGram
  linarith only [hh]

end ANNS.ChapterIII.Bidegree.FiberHodge
