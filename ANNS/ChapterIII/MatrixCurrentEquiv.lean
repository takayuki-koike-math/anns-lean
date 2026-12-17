module

public import ANNS.ChapterIII.PositiveCurrentCoordinates

/-! # ANNS III.1.5, pp.373–374. Recovering the phase and Hermitian coefficient distributions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open Matrix Positivity

open Transport

variable {A : H n → Matrix (Fin q) (Fin n) ℂ}

abbrev Coeffs (U : Opens (H n)) (p : ℕ) := Matrix (Index p n) (Index p n) (Current U)

def coefficients (p : ℕ) (S : Field (Current U) n) : Coeffs U p :=
  Matrix.of fun j k ↦ (I ^ (p*p))⁻¹ • readCoeff j k S

theorem matrixCurrent_recover {S : Field (Current U) n} (hs : S ∈ forms (Current U) n p p) :
    matrixCurrent selector (coefficients p S) = S := by
  refine Eq.trans ?_ (formula_93 hs)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficients,Matrix.of_apply,pair_selector,← smul_tmul,
    smul_inv_smul₀ (pow_ne_zero _ I_ne_zero)]

theorem tested_matrix (T : Coeffs U p) (φ : Test U) :
    tested U (matrixCurrent selector T) φ =
      ppForm selector (Matrix.of (fun j k ↦ T j k φ)) := by
  simp only [matrixCurrent,map_sum,Finset.sum_apply,tested_pure,ppForm,Matrix.of_apply]

theorem matrixCurrent_injective (U : Opens (H n)) (p : ℕ) :
    Function.Injective (fun T : Coeffs U p ↦ matrixCurrent selector T) := by
  intro S T he
  apply Matrix.ext
  intro j k
  apply ContinuousLinearMap.ext
  intro φ
  have hw := congrArg (fun L ↦ tested U L φ) he
  rw [tested_matrix,tested_matrix] at hw
  exact Matrix.ext_iff.mpr (ppForm_injective p n hw) j k

theorem recover_matrixCurrent (T : Coeffs U p) :
    coefficients p (matrixCurrent selector T) = T :=
  matrixCurrent_injective U p (matrixCurrent_recover (matrixCurrent_type selector T))

theorem tested_bar (S : Field (Current U) n) (φ : Test U) :
    tested U (barField (barCurrent U) S) φ = barAlg n (tested U S (barTest φ)) := by
  induction S using TensorProduct.inductionOn with
  | tmul T v => rw [barField_basic,tested_pure,tested_pure,barAlg_smul]; rfl
  | add a b ha hb => simp only [map_add,Pi.add_apply,ha,hb]

theorem matrixCurrent_real (T : Coeffs U p) :
    barField (barCurrent U) (matrixCurrent selector T) = matrixCurrent selector T ↔
      HermitianCurrent T := by
  constructor
  · intro he j k φ
    have hw := tested_bar (matrixCurrent selector T) (barTest φ)
    rw [he,barTest_barTest,tested_matrix,tested_matrix,bar_ppForm] at hw
    exact Matrix.ext_iff.mpr (ppForm_injective p n hw) k j
  · intro hh
    apply (distributionTable U).ext
    intro φ
    change tested U _ φ = tested U _ φ
    rw [tested_bar,tested_matrix,tested_matrix,bar_ppForm]
    apply congrArg (ppForm selector)
    apply Matrix.ext
    intro j k
    exact (by simpa only [barTest_barTest] using (hh k j (barTest φ)).symm :
      conj (T k j (barTest φ)) = T j k φ)

end ANNS.ChapterIII.Bidegree
