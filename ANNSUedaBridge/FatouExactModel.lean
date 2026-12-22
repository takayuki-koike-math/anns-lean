module

public import ANNSUedaBridge.FatouReciprocal

/-! # ANNS III.3.16. The full attracting region, formula for every iterate and no pole. -/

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

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

namespace Reciprocal

theorem nz (hR : 0 < R) (hw : w ∈ region R) : w ≠ 0 := by
  rintro rfl
  simp only [region,Set.mem_ofPred_eq,inv_zero,Complex.zero_re] at hw
  linarith

theorem regular (hR : 0 < R) : AnalyticOnNhd ℂ model (region R) := by
  intro w hw
  refine analyticAt_id.div (analyticAt_const.sub analyticAt_id) ?_
  change (1:ℂ) - w ≠ 0
  intro h
  rw [← sub_eq_zero.mp h] at hw
  simp only [region,Set.mem_ofPred_eq,inv_one,Complex.one_re] at hw
  linarith

theorem petal (hR : 0 < R) : Petal model (region R) := by
  have u : ∀ z ∈ Half R, model (flip z) = flip (z+1) := fun _ hz => intertwine hR hz
  rw [← image]
  exact (chart hR).petal advance u (by rw [image]; exact regular hR)

theorem abel (hR : 0 < R) : Coordinate model (region R) flip := by
  refine ⟨fun _ hw => flip_analytic (nz hR hw),?_,?_⟩
  · intro x _ y _ e
    simpa only [involution] using congrArg flip e
  intro w hw
  unfold flip
  rw [reciprocal (nz hR hw)]
  ring

theorem iterates (hR : 0 < R) (hw : w ∈ region R) (n : ℕ) :
    model^[n] w = w / (1 - n*w) := by
  have v := (abel hR).iterate (petal hR).maps hw n
  unfold flip at v
  have e : (model^[n] w)⁻¹ = (1 - n*w)/w := by
    rw [sub_div,one_div,mul_div_cancel_right₀ _ (nz hR hw)]
    linear_combination -v
  rw [← inv_inv (model^[n] w),e,inv_div]

theorem no_pole (hR : 0 < R) (hw : w ∈ region R) (n : ℕ) :
    1 - (n:ℂ)*w ≠ 0 := by
  intro t
  have e := iterates hR hw n
  rw [t,div_zero] at e
  exact nz hR ((petal hR).maps.iterate n hw) e

end Reciprocal
end Fatou
end
end ANNS.ChapterIII.Dynamics
