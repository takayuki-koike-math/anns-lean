module

public import ANNS.ChapterIII.RealFunctionForms
public import ANNS.ChapterIII.TotalAtPoint
public import ANNS.ChapterIII.EvaluateDc

/-! # ANNS III.2.22. The kernel of the real differential in degree zero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem total_zero {v : Local U} (hv : v ∈ totalDegree U 0) :
    ∃ f, scalar U f = v := by
  apply zero_form.mp
  have h : totalDegree U 0 ≤ degree U 0 0 := by
    apply Submodule.span_le.mpr
    rintro w ⟨p,q,hpq,hw⟩
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hpq
    exact hw
  exact h hv

theorem derivative_zero_iff (f : Scalar U) :
    d (direction U) (scalar U f) = 0 ↔ ∀ z ∈ U, fderiv ℝ f.val z = 0 := by
  constructor
  · intro h z hz
    ext v
    obtain ⟨h₁,h₂⟩ := directional_partials f hz v
    rw [real_deriv,← h₁,← h₂,← map_add,← map_add]
    change realizeOne v (evaluate U z (d (direction U) (scalar U f))) = 0
    rw [h,map_zero,map_zero]
  · intro h
    have eq (u : H n) : direction U u f = 0 := by
      apply scalar_ext
      intro z hz
      rw [(direction_eq f u hz).eq_of_nhds,h z hz]
      rfl
    change derive .hol (partialOp (direction U) .hol) (f ⊗ₜ[ℂ] 1) +
      derive .anti (partialOp (direction U) .anti) (f ⊗ₜ[ℂ] 1) = 0
    simp only [derive_simple,partialOp_apply,eq,smul_zero,add_zero,zero_tmul,Finset.sum_const_zero]

theorem closed_scalar_local (f : Scalar U) (hf : d (direction U) (scalar U f) = 0)
    (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, f.val z = f.val x := by
  have h := U.isOpen.isOpen_inter_preimage_of_fderiv_eq_zero (𝕜 := ℝ)
    (fun z hz ↦ (scalar_diff f hz).differentiableWithinAt)
    ((derivative_zero_iff f).mp hf) {f.val x}
  exact (h.eventually_mem (show x ∈ _ from ⟨hx,rfl⟩)).mono fun _ h ↦ h.2

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
