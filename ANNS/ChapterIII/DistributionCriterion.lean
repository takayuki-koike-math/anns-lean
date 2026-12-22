module

public import ANNS.ChapterIII.LeviTestTrace
public import ANNS.ChapterIII.PositiveDensity
public import ANNS.ChapterIII.PshHessian

/-! # ANNS III.2.82. Testing the current of a locally integrable real coefficient by directional traces. -/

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

def nonnegativeTrace (Ω : Opens (H n)) (f : H n → ℝ) : Prop :=
  ∀ v : H n, ∀ ψ : RTest Ω, (∀ x,0 ≤ ψ x) → 0 ≤ ∫ x, f x * traceDir v ψ x

theorem trace_integrable (hf : LocallyIntegrableOn f Ω volume) (v : H n) (ψ : RTest Ω) :
    Integrable (fun x ↦ f x * traceDir v ψ x) volume := by
  simpa only [ContinuousLinearMap.mul_apply',realTrace_apply,mul_comm] using
    (realTrace v ψ).integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hf

theorem trace_evaluation (hf : LocallyIntegrableOn f Ω volume) (v : H n) (ψ : RTest Ω) :
    value (matrixOf (entries (regular volume Ω (lift f))) (complexify Ω ψ)) v =
      (↑(∫ x, f x * traceDir v ψ x) : ℂ) := by
  have hi : LocallyIntegrableOn (lift f) Ω volume := ofRealCLM.locallyIntegrableOn_comp hf
  rw [entry_value,regular_apply volume hi,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [contract_real,Complex.ofReal_mul,Hypersurface.lift])

def semipositiveHessian (Ω : Opens (H n)) (f : H n → ℝ) (hn : 1 ≤ n) : Prop :=
  SemipositiveCurrent (Positivity.split hn) singleRow (entries (regular volume Ω (lift f)))

theorem current_criterion (hf : LocallyIntegrableOn f Ω volume) (hn : 1 ≤ n) :
    semipositiveHessian Ω f hn ↔ nonnegativeTrace Ω f := by
  simp only [semipositiveHessian,semipositive_iff hn,trace_evaluation hf,
    zero_le_real,nonnegativeTrace]

theorem smooth_criterion {U : Set (H n)} (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    Psh U (Plane.ofReal f) ↔ ∀ x ∈ U,∀ v : H n,0 ≤ traceDir v f x := by
  rw [psh_lines ho hf]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ forall_congr' fun v ↦ by
    rw [← trace_eq (hf.contDiffAt (ho.mem_nhds hx)),zero_le_real]

end ANNS.ChapterIII.Plurisubharmonic.Representation
