import ANNS

open ANNS.GraphMatrices ANNS.ChapterII Matrix

/-! These examples use the exported API as a downstream client would.
The two-vertex example works with positive, zero, and negative principal eigenvalues. -/

namespace ANNSExamples

def twoVertex (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, 1; 1, t]

theorem twoVertex_graph (t : ℝ) : GraphMatrix (twoVertex t) := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [twoVertex]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [twoVertex]
  · intro S hS hSc
    obtain ⟨i,hi⟩ := hS
    obtain ⟨j,hj⟩ := hSc
    refine ⟨i,hi,j,hj,?_⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    fin_cases i <;> fin_cases j <;> simp_all [twoVertex]

theorem twoVertex_eigen (t : ℝ) : EigenAt (twoVertex t) (t+1) (fun _ => 1) := by
  funext i
  fin_cases i <;> simp [twoVertex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

theorem twoVertex_principal (t : ℝ) : GreatestEigenvalue (twoVertex t) (t+1) := by
  obtain ⟨lam,_,_,_,hlam⟩ := theorem_2_5_positive_principal (twoVertex_graph t)
  have h := theorem_2_5_positive_unique (twoVertex_graph t) hlam
    (show Positive (fun _ : Fin 2 => (1 : ℝ)) from fun _ => zero_lt_one)
    (twoVertex_eigen t)
  rwa [← h] at hlam

-- Strictly negative diagonal entries are permitted by II.2.2.
example : ∃ w : Fin 2 → ℝ, Positive w ∧ Positive (-((twoVertex (-2)).mulVec w)) := by
  apply (proposition_2_2_real (twoVertex_graph (-2)) (twoVertex_principal (-2))).2.2.mp
  norm_num

-- Zero principal eigenvalue: the positive kernel criterion.
example : ∃ w : Fin 2 → ℝ, Positive w ∧ (twoVertex (-1)).mulVec w = 0 := by
  apply (proposition_2_2_real (twoVertex_graph (-1)) (twoVertex_principal (-1))).2.1.mp
  norm_num

-- Polynomial roots are found through the ANNS number.
example (p : Polynomial ℂ) (hp : 0 < p.degree) : ∃ z, p.IsRoot z :=
  ANNS.ChapterI.theorem_1_1_exists_root p hp

-- The one-variable analytic equivalence has an explicitly limited name.
example {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U :=
  (ANNS.ChapterIII.theorem_1_18_one_variable hU).mp hf

end ANNSExamples

-- A rigid rotation by one third has a periodic point on the actual unit complex circle.
open ANNS.ChapterIII in
example : ∃ n : ℕ, 0 < n ∧ ∃ z,
    Function.IsPeriodicPt
      (unitCircleMap (CircleDeg1Lift.translate (Multiplicative.ofAdd (1 / 3 : ℝ)))) n z := by
  apply (lemma_3_2_unitCircle_periodic_rational _
    (CircleDeg1Lift.toOrderIso
      (CircleDeg1Lift.translate (Multiplicative.ofAdd (1 / 3 : ℝ)))).continuous).mpr
  refine ⟨(1 / 3 : ℚ), ?_⟩
  rw [lemma_3_2_rotation_translation]
  norm_num
