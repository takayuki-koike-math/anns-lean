module

public import ANNSUedaBridge.SchroederConvergence

/-! # ANNS III.3.10. Estimating the nonlinear side of (252) by the weighted sum in (254) -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


theorem majorant (hp : 0 < p.radius) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ j : ℕ, 2 ≤ j → ‖p.coeff j‖ ≤ R * M^(j-2) := by
  obtain ⟨C,M,hc,hm,g⟩ := p.le_mul_pow_of_radius_pos hp
  have e : expansion p.coeff = p := coefficient_ext fun n => congrFun (expansion_coeff _) n
  refine ⟨C * M^2,M,by positivity,hm,?_⟩
  intro j hj
  have t := g j
  rw [← e,expansion,FormalMultilinearSeries.ofScalars_norm] at t
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]
  exact t

theorem norm_vertex (b : ℕ → ℂ) (xs : List ℕ) :
    ‖complexVertexProduct b xs‖ = vertexProduct (fun i => ‖b i‖) xs := by
  induction xs with
  | nil => simp [complexVertexProduct,vertexProduct]
  | cons i xs ih => simp only [complexVertexProduct,norm_mul,ih,vertexProduct]

theorem nonlinear_bound {R M : ℝ} (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2))
    (b : ℕ → ℂ) (n : ℕ) :
    ‖nonlinear a b n‖ ≤ weightedCoefficientSum R M (fun i => ‖b i‖) n := by
  unfold nonlinear weightedCoefficientSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro xs hx
  rw [norm_mul,← norm_vertex]
  exact mul_le_mul_of_nonneg_right (u _ ((coefficient_mem_partitions _ _).mp hx).1)
    (norm_nonneg _)

theorem Recursion.magnitude (hr : Recursion a μ b) {R M : ℝ}
    (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2)) {e : ℕ → ℝ}
    (he : ∀ j : ℕ, 2 ≤ j → e (j-1) ≤ ‖μ^j - μ‖) (n : ℕ) (hn : 2 ≤ n) :
    e (n-1) * ‖b n‖ ≤ weightedCoefficientSum R M (fun i => ‖b i‖) n := by
  refine (mul_le_mul_of_nonneg_right (he n hn) (norm_nonneg _)).trans ?_
  rw [← norm_mul,hr.step n hn]
  exact nonlinear_bound u _ _

end Schroeder

end
end ANNS.ChapterIII.Dynamics
