module

public import ANNS.ChapterIII.ControlledCoefficients

/-! # ANNS III.2.100. Integration on arbitrary test tensors from a single induced-volume L¹ hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

def atPoint (g : H n → ℝ) (η : Field (Test Ω) n) (z : Model p) : ℂ :=
  (P.w z : ℂ) * (g (P.F z) : ℂ) * sample (P.L z) (ev (P.F z) η)

theorem atPoint_simple (g : H n → ℝ) (φ : Test Ω) (w : Alg n) (z : Model p) :
    P.atPoint g (φ ⊗ₜ[ℂ] w) z = P.coeff g w z * φ (P.F z) := by
  rw [atPoint,ev_simple,map_smul,smul_eq_mul,coeff]
  ring

theorem atPoint_add (g : H n → ℝ) (η θ : Field (Test Ω) n) :
    P.atPoint g (η+θ) = fun z ↦ P.atPoint g η z + P.atPoint g θ z := by
  funext z
  rw [atPoint,map_add,map_add,mul_add]
  rfl

theorem integrable_test (hg : P.L1 g) (η : Field (Test Ω) n) :
    IntegrableOn (P.atPoint g η) P.box MeasureTheory.volume := by
  induction η using TensorProduct.inductionOn with
  | tmul φ w =>
    rw [show P.atPoint g (φ ⊗ₜ[ℂ] w) = _ from funext (P.atPoint_simple g φ w)]
    exact (P.integrable_coeff hg w).mul_continuousOn (φ.continuous.comp_continuousOn P.point)
      P.compact
  | add u v hu hv =>
    rw [atPoint_add]
    exact hu.add hv

def integral (hg : P.L1 g) : Field (Test Ω) n →ₗ[ℂ] ℂ where
  toFun η := ∫ z in P.box, P.atPoint g η z
  map_add' η θ := by
    rw [atPoint_add,integral_add (P.integrable_test hg η) (P.integrable_test hg θ)]
  map_smul' r η := by
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [atPoint,map_smul,map_smul,smul_eq_mul,atPoint]
    ring

theorem integral_simple (hg : P.L1 g) (φ : Test Ω) (w : Alg n) :
    P.integral hg (φ ⊗ₜ[ℂ] w) = ∫ z in P.box, P.coeff g w z * φ (P.F z) := by
  change (∫ z in P.box, P.atPoint g (φ ⊗ₜ[ℂ] w) z) = _
  simp_rw [atPoint_simple]

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
