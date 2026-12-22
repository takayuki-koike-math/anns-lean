module

public import ANNSUedaBridge.HermanMirrorAverage

/-! # ANNS III.3.11. Coordinates of a balanced correction. -/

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
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem chart_of_contraction (h : LipschitzWith (1/2) H) :
    ∃ P : ℂ ≃ₜ ℂ, ∀ z : ℂ, P z = z + H z := by
  let L := ContinuousLinearEquiv.refl ℝ ℂ
  have e : ApproximatesLinearOn (fun z => z + H z) (L : ℂ →L[ℝ] ℂ) univ (1/2) := by
    intro x _ y _
    have t := h.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at t
    change ‖x + H x - (y + H y) - (x-y)‖ ≤ _
    rw [show x + H x - (y + H y) - (x-y) = H x - H y by abel]
    exact t
  have n : (1/2 : ℝ≥0) < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    norm_num
  exact ⟨e.toHomeomorph _ (.inr n),fun _ => rfl⟩

theorem balanced_chart (u : Response A M F G H) (m : M ≤ 1/8) :
    ∃ P : ℂ ≃ₜ ℂ, ∀ z : ℂ, P z = z + balance H z :=
  chart_of_contraction (balance_lip (u.lipschitz m))

theorem chart_diff (u : Response A M F G H) (h : ∀ z, P z = z + balance H z) (z) :
    HasFDerivAt P (jac (1+balance G z) (balance F z)) z := by
  have i : HasFDerivAt id (jac 1 0) z := by
    refine (hasFDerivAt_id _).congr_fderiv ?_
    ext1 w
    simp [jac_apply]
  have e := i.add (balance_diff u.diff z)
  rw [← jac_add,zero_add] at e
  exact e.congr_of_eventuallyEq (Eventually.of_forall h)
end Herman
end
end ANNS.ChapterIII.Dynamics
