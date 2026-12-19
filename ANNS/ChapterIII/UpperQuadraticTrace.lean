module

public import ANNS.ChapterIII.CurrentLelongNumber
public import ANNS.ChapterIII.StrictPsh
public import ANNS.ChapterIII.LogSystemBounds

/-! # ANNS III.2.104. A quadratic upper bound on the Hessian excludes logarithmic poles -/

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


open LelongNumber
variable {S T : CoeffCurrent Ω}

open Strict
variable {B : ℝ} {A : Fin n → Fin n → H n → ℂ}

theorem square_trace (v z : H n) : traceDir v square z = square v := by
  apply Complex.ofReal_injective
  rw [trace_eq (smooth_square.contDiffAt.of_le (by simp)),← value_eq_h]
  change value (Strict.matrix square z) v = _
  rw [matrix_square,value,FubiniStudy.sq_coe]
  simp only [Matrix.one_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,one_mul]

theorem quadratic_ibp (v : H n) (ψ : RTest Ω) (B : ℝ) :
    (∫ z,(B • square) z * traceDir v ψ z) = B * square v * ∫ z,ψ z := by
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,trace_ibp v smooth_square ψ.contDiff ψ.hasCompactSupport]
  simp only [square_trace,integral_const_mul]

theorem finite_of_trace_bound [NeZero n] (hu : Potential Ω u) (hx : x ∈ Ω)
    (hB : 0 < B) (ht : ∀ (v : H n) (ψ : RTest Ω), (∀ z,0 ≤ ψ z) →
      (∫ z,realValue u z * traceDir v ψ z) ≤ B * square v * ∫ z,ψ z) : u x ≠ ⊥ := by
  let f : H n → ℝ := B • square
  have hf : LocallyIntegrableOn f Ω MeasureTheory.volume :=
    (smooth_square.continuous.const_smul B).locallyIntegrable.locallyIntegrableOn _
  have hn : nonnegativeTrace Ω (f - realValue u) := by
    intro v ψ hp
    rw [trace_sub hf hu.integrable,sub_nonneg,quadratic_ibp]
    exact ht v ψ hp
  obtain ⟨w,hw⟩ := (weak_iff (hf.sub hu.integrable)).mp hn
  have he : RepOn Ω f (u+w) := by
    refine ⟨hu.psh.add hw.psh Ω.isOpen,?_⟩
    filter_upwards [hu.repr.ae,hw.ae] with z hz hz'
    rw [Pi.add_apply,hz,hz']
    simp [Plane.ofReal,← WithBot.coe_add,add_sub_cancel]
  have hv : RepOn Ω f (Plane.ofReal f) := ⟨square_psh _ Ω.isOpen hB,EventuallyEq.rfl⟩
  have he' := he.unique hv Ω.isOpen hx
  intro e
  rw [Pi.add_apply,e,WithBot.bot_add] at he'
  exact WithBot.coe_ne_bot he'.symm

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
