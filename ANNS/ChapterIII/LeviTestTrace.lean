module

public import ANNS.ChapterIII.DistributionHessian

/-! # ANNS III.2.82. Directional contraction on tests is one quarter of the real two-direction trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

def traceDir (v : H n) (f : H n → ℝ) (x : H n) : ℝ :=
  (sndD f x v v + sndD f x (I • v) (I • v))/4

theorem trace_eq (hf : ContDiffAt ℝ 2 f x) (v : H n) :
    (traceDir v f x : ℂ) = h (hessian (lift f) x) v v := by
  rw [← levi_matrix (smooth_lift hf)]
  exact (form_real_diag hf v).symm

def contractTest (v : H n) (φ : Test Ω) : Test Ω :=
  ∑ i,∑ j,(v i * conj (v j)) • mixedTest i j φ

theorem contractTest_apply (v : H n) (φ : Test Ω) (x : H n) :
    contractTest v φ x = h (hessian φ x) v v := by
  let ev : Test Ω →ₗ[ℂ] ℂ := ⟨⟨fun φ ↦ φ x,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change ev (contractTest v φ) = _
  simp only [contractTest,map_sum,map_smul,smul_eq_mul,← value_eq_h,value]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change _ * mixedTest i j φ x = _
    rw [mixedTest_apply]
    ring

theorem entry_value (T : Current Ω) (v : H n) (φ : Test Ω) :
    value (matrixOf (entries T) φ) v = T (contractTest v φ) := by
  simp only [contractTest,map_sum,map_smul,smul_eq_mul,value,matrixOf,Matrix.of_apply,transpose_pair]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem contract_real (v : H n) (ψ : RTest Ω) (x : H n) :
    contractTest v (complexify Ω ψ) x = (traceDir v ψ x : ℂ) := by
  rw [contractTest_apply,trace_eq (ψ.contDiff.contDiffAt.of_le (by simp))]
  rfl

def realTrace (v : H n) (ψ : RTest Ω) : RTest Ω :=
  partRe (contractTest v (complexify Ω ψ))

theorem realTrace_apply (v : H n) (ψ : RTest Ω) (x : H n) :
    realTrace v ψ x = traceDir v ψ x := by
  change (contractTest v (complexify Ω ψ) x).re = _
  rw [contract_real,ofReal_re]

end ANNS.ChapterIII.Plurisubharmonic.Representation
