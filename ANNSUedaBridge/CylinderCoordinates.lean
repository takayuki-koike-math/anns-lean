module

public import ANNSUedaBridge.CylinderJacobian

/-! # ANNS III.3.12. A global coordinate close to the identity. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


open scoped NNReal
theorem Response.lipschitz (d : Response A M F G H) (hm : M ≤ 1/8) :
    LipschitzWith (1/2) H := by
  apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z => (d.diff z).differentiableAt)
  intro z
  rw [(d.diff z).fderiv,← NNReal.coe_le_coe]
  simp only [coe_nnNorm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact (jac_le _ _).trans (by linarith only [hm,d.in_bound z,d.out_bound z])

theorem Response.coordinates (d : Response A M F G H) (hm : M ≤ 1/8) :
    ∃ P : ℂ ≃ₜ ℂ, ∀ z : ℂ, P z = z + H z := by
  let L := ContinuousLinearEquiv.refl ℝ ℂ
  have ha : ApproximatesLinearOn (fun z => z + H z) (L : ℂ →L[ℝ] ℂ) univ (1/2) := by
    intro x _ y _
    have ht := (d.lipschitz hm).dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at ht
    change ‖x + H x - (y + H y) - (x-y)‖ ≤ _
    rw [show x + H x - (y + H y) - (x-y) = H x - H y by abel]
    exact ht
  have hn : (1/2 : ℝ≥0) < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    norm_num
  exact ⟨ha.toHomeomorph _ (.inr hn),fun _ => rfl⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
