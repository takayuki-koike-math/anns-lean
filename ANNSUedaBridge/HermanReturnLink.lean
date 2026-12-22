module

public import ANNSUedaBridge.HermanReturnForward

/-! # ANNS III.3.11. The real return relation needs only one analytic coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift
variable {θ x y t r C : ℝ} {n m k : ℕ} {V L W : CircleDeg1Liftˣ}
  {A : ℝ ≃o ℝ} {B : ℝ → ℝ}

/-- A step of renormalization. Only conjugation of the period and
normalization by the continued-fraction digit are recorded. -/
def ReturnStep (V W : CircleDeg1Liftˣ) (θ : ℝ) : Prop :=
  ∃ A : ℝ ≃o ℝ, ∃ a : Normalizes V A, a.next θ = W

theorem ReturnStep.rotation (j : ReturnStep V W (alpha θ n)) (h : Irrational θ)
    (a : (V:CircleDeg1Lift).translationNumber = alpha θ n) :
    (W:CircleDeg1Lift).translationNumber = alpha θ (n+1) := by
  obtain ⟨_,f,rfl⟩ := j
  exact f.gauss h a

theorem ReturnStep.conjugate (j : ReturnStep V W (alpha θ n)) (h : Irrational θ) :
    RotationConjugate W (alpha θ (n+1)) ↔ RotationConjugate V (alpha θ n) := by
  obtain ⟨_,f,rfl⟩ := j
  rw [alpha_succ]
  exact f.iff_conjugate (alpha_pos h _)

theorem ReturnStep.analytic (j : ReturnStep V W θ) :
    AnalyticOnNhd ℝ (W:CircleDeg1Lift) univ ∧
    AnalyticOnNhd ℝ (↑W⁻¹:CircleDeg1Lift) univ := by
  obtain ⟨_,f,rfl⟩ := j
  exact ⟨f.next_hol θ,f.next_inv θ⟩

theorem return_step_of_relations
    (hol : ∀ x, AnalyticAt ℝ A x) (inv : ∀ x, AnalyticAt ℝ A.symm x)
    (v : ∀ x : ℝ, A ((V:CircleDeg1Lift) x) = A x + 1)
    (w : ∀ x : ℝ, A (x+1) = (W:CircleDeg1Lift) (A x) + ⌊θ⁻¹⌋) :
    ReturnStep V W θ := by
  let a : Normalizes V A := ⟨hol,inv,v⟩
  refine ⟨A,a,Units.ext ?_⟩
  ext x
  rw [a.next_apply,w,A.apply_symm_apply,add_sub_cancel_right]

end Herman
end
end ANNS.ChapterIII.Dynamics
