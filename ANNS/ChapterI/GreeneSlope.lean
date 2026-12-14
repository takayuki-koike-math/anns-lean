module

public import ANNS.ChapterI.GreeneEvaluation

/-! # Compact-open continuity of derivative evaluations for closed spaces of smooth functions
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
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}

theorem derivative_functional [BaireSpace H] (φ : E → M) (x v : E)
    (hs : ∀ f : H,DifferentiableAt ℝ (f.val ∘ φ) x) :
    ∃ L : H →L[ℝ] ℝ,∀ f,L f = fderiv ℝ (f.val ∘ φ) x v := by
  let : UniformSpace H := IsTopologicalAddGroup.rightUniformSpace H
  let : IsUniformAddGroup H := isUniformAddGroup_of_addCommGroup
  let V : E → H →L[ℝ] ℝ := fun y ↦ ⟨ev H (φ y),ev_continuous H _⟩
  let g : ℝ → H →L[ℝ] ℝ := fun t ↦ t⁻¹ • (V (x+t • v) - V x)
  let d : H → ℝ := fun f ↦ fderiv ℝ (f.val ∘ φ) x v
  have ht : Tendsto (fun t f ↦ g t f) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    rw [tendsto_pi_nhds]
    intro f
    have ha : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hb : HasFDerivAt (f.val ∘ φ) (fderiv ℝ (f.val ∘ φ) x) ((fun t : ℝ ↦ x+t • v) 0) := by
      simpa only [zero_smul,add_zero] using (hs f).hasFDerivAt
    have hr := (hb.comp_hasDerivAt 0 ha).tendsto_slope_zero
    simp only [Function.comp_apply,zero_add,zero_smul,add_zero] at hr
    exact hr
  exact ⟨continuousLinearMapOfTendsto g ht,fun _ ↦ rfl⟩

end ANNS.GreeneWu
