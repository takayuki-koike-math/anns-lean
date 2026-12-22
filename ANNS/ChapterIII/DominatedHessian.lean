module

public import ANNS.ChapterIII.UpperQuadraticTrace

/-! # ANNS III.2.104. Domination of all entries by volume excludes a pole of any local potential -/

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

theorem directional_bound (a : Matrix (Fin n) (Fin n) ℂ) (hB : 0 ≤ B)
    (ha : ∀ i j,‖a i j‖ ≤ B) (v : H n) :
    ‖value a v‖ ≤ (n:ℝ)^2 * B * square v := by
  have h (i j) : ‖v i‖ * ‖v j‖ ≤ square v := by
    have h₁ : ‖v i‖ ^ 2 ≤ square v := sq_le_sumSq v i
    have h₂ : ‖v j‖ ^ 2 ≤ square v := sq_le_sumSq v j
    nlinarith [_root_.sq_nonneg (‖v i‖ - ‖v j‖)]
  refine le_trans ?_ (show (∑ _ : Fin n,∑ _ : Fin n,B * square v) ≤ (n:ℝ)^2 * B * square v by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
  exact mul_le_mul (ha i j) (h i j) (by positivity) hB

/-- Uniform order-zero estimates against nonnegative scalar tests. -/
def DominatedEntries (S : CoeffCurrent Ω) : Prop :=
  ∃ D : Matrix11 Ω,S = matrixCurrent singleRow D ∧
    ∃ B : ℝ,0 < B ∧ ∀ i j,∀ ψ : RTest Ω,(∀ z,0 ≤ ψ z) →
      ‖D i j (complexify Ω ψ)‖ ≤ B * ∫ z,ψ z

theorem HasPotential.finite_of_dominated [NeZero n] (hs : HasPotential S u)
    (hx : x ∈ Ω) (hd : DominatedEntries S) : u x ≠ ⊥ := by
  obtain ⟨hu,rfl⟩ := hs
  obtain ⟨D,he,B,hB,hD⟩ := hd
  rw [current,hessian_eq,matrix_inj] at he
  subst D
  have hn := NeZero.pos n
  refine finite_of_trace_bound hu hx (B := (n:ℝ)^2 * B) (by positivity) ?_
  intro v ψ hp
  have hh := directional_bound (matrixOf (entries
    (regular MeasureTheory.volume Ω (lift (realValue u)))) (complexify Ω ψ))
      (mul_nonneg hB.le (integral_nonneg hp)) (fun i j ↦ hD i j ψ hp) v
  rw [trace_evaluation hu.integrable,Complex.norm_real,Real.norm_eq_abs] at hh
  exact ((le_abs_self _).trans hh).trans_eq (by ring)

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
