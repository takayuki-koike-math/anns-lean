module

public import ANNS.ChapterIII.MissingMixedMonomial

/-! # ANNS III.2.104. Distinct ideals with weights differing by at most log 2 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → E → ℂ} {p : κ → E → ℂ}


namespace DifferentIdeals
open ComplexTangent
open scoped Matrix

def allQuadratics : Option (Fin 2) → H 2 → ℂ
  | none => mixed
  | some i => squares i

theorem analytic : ∀ i,AnalyticAt ℂ (allQuadratics i) 0
  | none => mixed_analytic
  | some i => square_analytic i

theorem span_all :
    Ideal.span (range fun i ↦ Oka.germAt (allQuadratics i) 0 (analytic i)) = J := by
  rw [J,I,← Ideal.span_union]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|h)
  · exact ⟨some i,rfl⟩
  exact ⟨none,h.symm⟩

theorem compare_sq (z : H 2) :
    sumSq (fun i ↦ squares i z) ≤ sumSq (fun i ↦ allQuadratics i z) ∧
    sumSq (fun i ↦ allQuadratics i z) ≤ 2 * sumSq (fun i ↦ squares i z) := by
  simp only [sumSq,Fintype.sum_option,allQuadratics,Fin.sum_univ_two,squares,mixed,
    norm_pow,norm_mul]
  constructor
  · exact le_add_of_nonneg_left (_root_.sq_nonneg _)
  nlinarith [_root_.sq_nonneg (‖z 0‖^2 - ‖z 1‖^2),_root_.sq_nonneg (‖z 0‖^2),
    _root_.sq_nonneg (‖z 1‖^2)]

theorem bounded (z : H 2) :
    system squares z ≤ system allQuadratics z ∧
    system allQuadratics z ≤ system squares z + (↑(Real.log 2) : WithBot ℝ) := by
  obtain ⟨h,h'⟩ := compare_sq z
  have he := system_le (g := squares) (p := allQuadratics) (x := z)
    (B := 1) zero_lt_one (by simpa)
  simp only [Real.log_one,WithBot.coe_zero,add_zero] at he
  exact ⟨he,system_le (by norm_num : (0:ℝ)<2) h'⟩

theorem strict_with_bounded_difference :
    I < Ideal.span (range fun i ↦ Oka.germAt (allQuadratics i) 0 (analytic i)) ∧
      ∀ z : H 2,system squares z ≤ system allQuadratics z ∧
        system allQuadratics z ≤ system squares z + (↑(Real.log 2) : WithBot ℝ) := by
  rw [span_all]
  exact ⟨strict,bounded⟩

end DifferentIdeals

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
