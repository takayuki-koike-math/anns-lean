module

public import ANNS.ChapterI.CircleSmoothSections
public import ANNS.ChapterI.CircleDifferentialOperators

/-! # Actual differential operators on smooth functions on the quotient circle

Periodic derivatives descend to the circle itself. The operator is a complex
linear map on actual smooth circle functions, with the exact periodic lift
used in ANNS I.8.27; no derivative formula is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function
open scoped ContDiff Manifold Classical

namespace ANNS.CircleSobolev

local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def smoothDescend (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2*Real.pi)) : smoothCircle := by
  have hg : ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) ∞ hp.lift :=
    (CircleStandard.contMDiff_iff_periodic_lift (2*Real.pi)).mpr (by simpa only [Periodic.lift_coe] using hf)
  refine ⟨⟨hp.lift,hg.continuous⟩,?_⟩
  change ContDiff ℝ ∞ (fun t : ℝ ↦ hp.lift (t : AddCircle (2*Real.pi)))
  simpa only [Periodic.lift_coe] using hf

theorem smoothDescend_coe (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2*Real.pi)) (t : ℝ) :
    (smoothDescend f hf hp).val (t : AddCircle (2*Real.pi))=f t := hp.lift_coe t

theorem smoothCircle_ext_lift {f g : smoothCircle}
    (h : ∀ t : ℝ,f.val (t : AddCircle (2*Real.pi))=g.val (t : AddCircle (2*Real.pi))) : f=g := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

def smoothDerivative (m : ℕ) (f : smoothCircle) : smoothCircle :=
  smoothDescend (iteratedDeriv m (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))))
    (CircleOperators.iteratedDeriv_smooth (smoothCircle_contDiff f) m)
    (CircleOperators.periodic_iteratedDeriv (smoothCircle_periodic f) m)

theorem smoothDerivative_coe (m : ℕ) (f : smoothCircle) (t : ℝ) :
    (smoothDerivative m f).val (t : AddCircle (2*Real.pi))=
      iteratedDeriv m (fun u : ℝ ↦ f.val (u : AddCircle (2*Real.pi))) t :=
  smoothDescend_coe _ _ _ t

def smoothDerivativeLM (m : ℕ) : smoothCircle →ₗ[ℂ] smoothCircle where
  toFun := smoothDerivative m
  map_add' f g := by
    apply smoothCircle_ext_lift
    intro t
    change (smoothDerivative m (f+g)).val (t : AddCircle (2*Real.pi))=
      (smoothDerivative m f).val (t : AddCircle (2*Real.pi))+(smoothDerivative m g).val (t : AddCircle (2*Real.pi))
    simp only [smoothDerivative_coe]
    exact iteratedDeriv_add ((smoothCircle_contDiff f).of_le (by simp)).contDiffAt
      ((smoothCircle_contDiff g).of_le (by simp)).contDiffAt
  map_smul' c f := by
    apply smoothCircle_ext_lift
    intro t
    change (smoothDerivative m (c • f)).val (t : AddCircle (2*Real.pi))=
      c*(smoothDerivative m f).val (t : AddCircle (2*Real.pi))
    simp only [smoothDerivative_coe]
    exact iteratedDeriv_const_mul c ((smoothCircle_contDiff f).of_le (by simp)).contDiffAt

def smoothMultiplyLM (a : smoothCircle) : smoothCircle →ₗ[ℂ] smoothCircle where
  toFun f := ⟨a.val*f.val,(smoothCircle_contDiff a).mul (smoothCircle_contDiff f)⟩
  map_add' f g := by apply smoothCircle_ext_lift; intro t; exact mul_add _ _ _
  map_smul' c f := by apply smoothCircle_ext_lift; intro t; exact mul_left_comm _ _ _

def smoothOperator (m : ℕ) (a : Fin (m+1) → smoothCircle) : smoothCircle →ₗ[ℂ] smoothCircle :=
  ∑ i : Fin (m+1),(smoothMultiplyLM (a i)).comp (smoothDerivativeLM i.val)

theorem smoothOperator_coe (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) (t : ℝ) :
    (smoothOperator m a f).val (t : AddCircle (2*Real.pi))=
      CircleOperators.applyOperator m (fun i u ↦ (a i).val (u : AddCircle (2*Real.pi)))
        (fun u ↦ f.val (u : AddCircle (2*Real.pi))) t := by
  simp only [smoothOperator,LinearMap.sum_apply,LinearMap.comp_apply,CircleOperators.applyOperator,
    Submodule.coe_sum,ContinuousMap.sum_apply]
  change (∑ i : Fin (m+1),(a i).val (t : AddCircle (2*Real.pi))*
    (smoothDerivative i.val f).val (t : AddCircle (2*Real.pi)))=_
  simp only [smoothDerivative_coe]

end ANNS.CircleSobolev
