module

public import ANNS.ChapterIII.ConeTesting

/-! # ANNS III.2.100. Equality of complex Hessian currents detected by both signs of their difference -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

abbrev L1 (Ω : Opens (H n)) (f : H n → ℝ) :=
  LocallyIntegrableOn f Ω MeasureTheory.volume

def hessianCurrent (Ω : Opens (H n)) (f : H n → ℝ) : CoeffCurrent Ω :=
  Complex.I • onCurrents Ω .hol (onCurrents Ω .anti
    (regular MeasureTheory.volume Ω (lift f) ⊗ₜ[ℂ] 1))

theorem hessian_eq (Ω : Opens (H n)) (f : H n → ℝ) :
    hessianCurrent Ω f =
      matrixCurrent singleRow (entries (regular MeasureTheory.volume Ω (lift f))) :=
  iddbar_current _

theorem equality_trace (hf : L1 Ω f) (hg : L1 Ω g) :
    hessianCurrent Ω f = hessianCurrent Ω g ↔
      ∀ (v : H n) (ψ : RTest Ω), (∀ z,0 ≤ ψ z) →
        (∫ z,f z * traceDir v ψ z) = ∫ z,g z * traceDir v ψ z := by
  rw [hessian_eq,hessian_eq,matrix_inj]
  constructor
  · intro h v ψ _
    apply Complex.ofReal_injective
    rw [← trace_evaluation hf v ψ,← trace_evaluation hg v ψ,h]
  intro h
  apply equal_matrix
  intro v ψ hp
  rw [trace_evaluation hf,trace_evaluation hg,h v ψ hp]

theorem trace_sub (hf : L1 Ω f) (hg : L1 Ω g) (v : H n) (ψ : RTest Ω) :
    (∫ z, (f-g) z * traceDir v ψ z) =
    (∫ z, f z * traceDir v ψ z) - ∫ z, g z * traceDir v ψ z := by
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (trace_integrable hf v ψ) (trace_integrable hg v ψ)

theorem hessian_eq_iff (hf : L1 Ω f) (hg : L1 Ω g) :
    hessianCurrent Ω f = hessianCurrent Ω g ↔
      nonnegativeTrace Ω (f-g) ∧ nonnegativeTrace Ω (g-f) := by
  rw [equality_trace hf hg]
  simp only [nonnegativeTrace,trace_sub hf hg,trace_sub hg hf,sub_nonneg]
  exact ⟨fun h ↦ ⟨fun v ψ hp ↦ (h v ψ hp).ge,fun v ψ hp ↦ (h v ψ hp).le⟩,
    fun ⟨hp,hm⟩ v ψ h ↦ le_antisymm (hm v ψ h) (hp v ψ h)⟩

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
