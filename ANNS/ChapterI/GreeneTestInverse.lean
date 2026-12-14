module

public import ANNS.ChapterI.GreeneRealProducts

/-! # Inverting a bounded-below test map and solving its weak transpose
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open scoped RealInnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup E] [Module ℝ E]

theorem extend_from_subspace (S : Submodule ℝ H) (L : S →L[ℝ] H) :
    ∃ G : H →L[ℝ] H,∀ x : S,G x = L x := by
  let V := S.topologicalClosure
  let : CompleteSpace V := S.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let i : S →L[ℝ] V := ⟨Submodule.inclusion S.le_topologicalClosure,continuous_subtypeVal.subtype_mk _⟩
  have hi : Isometry i := fun _ _ ↦ rfl
  have hd : DenseRange i := by
    intro x
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
    change x.val ∈ closure (range (Subtype.val : S → H))
    rw [Subtype.range_val]
    exact x.property
  refine ⟨(L.extend i).comp V.orthogonalProjectionOnto,fun x ↦ ?_⟩
  change (L.extend i) (V.orthogonalProjectionOnto (i x).val) = _
  rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,L.extend_eq hd hi.isUniformInducing]

theorem test_inverse {A B : E →ₗ[ℝ] H} {c : ℝ} (h : ∀ f,‖B f‖ ≤ c * ‖A f‖) :
    ∃ G : H →L[ℝ] H,∀ f,G (A f) = B f := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  have he (z : LinearMap.range A) : A (g z) = z.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg z)
  let L := (B.comp g).mkContinuous c fun z ↦ by
    simpa only [LinearMap.comp_apply,he,Submodule.norm_coe] using h (g z)
  obtain ⟨G,hG⟩ := extend_from_subspace _ L
  refine ⟨G,fun f ↦ (hG (A.rangeRestrict f)).trans ?_⟩
  have hp : B (f - g (A.rangeRestrict f)) = 0 := by
    apply norm_le_zero_iff.mp
    apply (h _).trans
    rw [map_sub,he,show (A.rangeRestrict f).val = A f from rfl,sub_self,norm_zero,mul_zero]
  rw [map_sub,sub_eq_zero] at hp
  exact hp.symm

theorem weak_inverse {A B : E →ₗ[ℝ] H} {c : ℝ} (h : ∀ f,‖B f‖ ≤ c * ‖A f‖) :
    ∃ G : H →L[ℝ] H,∀ u f,⟪G u,A f⟫ = ⟪u,B f⟫ := by
  obtain ⟨G,hG⟩ := test_inverse h
  exact ⟨G.adjoint,fun u f ↦ by rw [ContinuousLinearMap.adjoint_inner_left,hG]⟩

end ANNS.GreeneWu
