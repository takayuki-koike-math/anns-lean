module

public import ANNS.ChapterIII.VariableTraceOrder

/-! # ANNS III.2.113. Subtracting a continuous (1,1) density from the Hessian current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open Plurisubharmonic.PotentialCurrent
open Function

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}


variable {D : H n → Mat n}

theorem regular_test_re (hd : ContinuousOn D Ω) (hp : ∀ z ∈ Ω,(D z).PosSemidef)
    (v : H n) (ψ : RTest Ω) :
    value (matrixOf (regularMatrix MeasureTheory.volume Ω D) (complexify Ω ψ)) v =
      ((∫ z,(h (D z) v v).re * ψ z : ℝ) : ℂ) := by
  have hs (i j : Fin n) : LocallyIntegrableOn (fun z ↦ D z i j) Ω MeasureTheory.volume := by
    have hc : Continuous (fun M : Mat n ↦ M i j) := by fun_prop
    exact (hc.comp_continuousOn hd).locallyIntegrableOn Ω.isOpen.measurableSet
  rw [((regular_density (D := D) hs).line v).2 (complexify Ω ψ),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  change value (D z) v * (ψ z : ℂ) = ((h (D z) v v).re * ψ z : ℝ)
  rw [value_eq_h,Complex.ofReal_mul]
  by_cases hz : z ∈ Ω
  · congr 1
    exact Complex.ext rfl (Complex.nonneg_iff.mp (h_semidef (hp z hz) v)).2.symm
  simp [ψ.zero_on_compl hz]

theorem direction_sub (T S : Matrix (Fin n) (Fin n) (Current Ω))
    (φ : Test Ω) (v : H n) :
    value (matrixOf (T-S) φ) v = value (matrixOf T φ) v - value (matrixOf S φ) v := by
  simp [value,matrixOf,sub_mul,Finset.sum_sub_distrib]

theorem difference_criterion (hf : LocallyIntegrableOn f Ω MeasureTheory.volume)
    (hd : ContinuousOn D Ω) (hp : ∀ z ∈ Ω,(D z).PosSemidef) (hn : 1 ≤ n) :
    SemipositiveCurrent (Positivity.split hn) singleRow
      (entries (regular MeasureTheory.volume Ω (lift f)) -
        regularMatrix MeasureTheory.volume Ω D) ↔
      TraceLower Ω f (fun v z ↦ (h (D z) v v).re) := by
  simp only [semipositive_iff hn,direction_sub,trace_evaluation hf,regular_test_re hd hp,
    ← Complex.ofReal_sub,Complex.zero_le_real,sub_nonneg,TraceLower]

end ANNS.ChapterIII.Plurisubharmonic.Representation
