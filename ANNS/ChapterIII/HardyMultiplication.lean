module

public import ANNS.ChapterIII.HardySphereMultiplier
public import ANNS.ChapterIII.HardyExtensionality

/-! # ANNS III.1.24. Multiplication on the completed function space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r} {M : ℝ} {b : E × W ι → ℂ}

theorem analytic_mul_bound (hM : 0 ≤ M) (hb : RegularOn K r b) (hf : RegularOn K r f)
    (h : ∀ p ∈ K ×ˢ closedBall 0 r, ‖b p‖ ≤ M) :
    ‖ofAnalytic hr (hb.mul hf)‖ ≤ M * ‖ofAnalytic hr hf‖ := by
  rw [← Submodule.norm_coe,← Submodule.norm_coe]
  refine (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg _))).mpr fun x ↦ ?_
  have hi := trace_mul_le hr.le hM (slice_regular hb x.property) (slice_regular hf x.property)
    (fun z ↦ h (x.val,r • z.val) ⟨x.property,sphere_mem hr.le z⟩)
  exact hi.trans (mul_le_mul_of_nonneg_left ((slices hr hf).norm_coe_le_norm x) hM)

omit [CompactSpace ↥K] in
theorem closed_bound (hr : 0 < r) (hb : RegularOn (closure U) r b)
    (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ M) :
    ∀ p ∈ closure U ×ˢ closedBall 0 r, ‖b p‖ ≤ M := by
  have he : closure (U ×ˢ ball (0 : W ι) r) = closure U ×ˢ closedBall 0 r := by
    rw [closure_prod_eq,closure_ball 0 hr.ne']
  intro p hp
  exact le_on_closure (f := fun p ↦ ‖b p‖) (g := fun _ ↦ M) h
    (by rw [he];exact hb.continuousOn.norm) continuousOn_const (he.symm ▸ hp)

theorem has_bound (hb : RegularOn K r b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K ×ˢ closedBall 0 r, ‖b p‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥K)
    |>.prod (isCompact_closedBall (0 : W ι) r)).exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max 0 M,le_max_left _ _,fun p hp ↦ (hM p hp).trans (le_max_right _ _)⟩

variable [Nonempty ι]

def mulLinear (hr : 0 < r) (hb : RegularOn K r b) : A K ι hr →ₗ[ℂ] A K ι hr where
  toFun a := ofAnalytic hr (hb.mul (representative_regular a))
  map_add' a c := by
    refine ev_ext fun p hp ↦ ?_
    rw [map_add,ev_ofAnalytic _ _ hp,ev_ofAnalytic _ _ hp,ev_ofAnalytic _ _ hp]
    simp only [← ev_eq _ hp,map_add,mul_add]
  map_smul' c a := by
    refine ev_ext fun p hp ↦ ?_
    rw [map_smul,ev_ofAnalytic _ _ hp,ev_ofAnalytic _ _ hp]
    simp only [← ev_eq _ hp,map_smul,smul_eq_mul,RingHom.id_apply,mul_left_comm]

theorem mulLinear_bound (hM : 0 ≤ M) (hb : RegularOn K r b)
    (h : ∀ p ∈ K ×ˢ closedBall 0 r, ‖b p‖ ≤ M) (a : A K ι hr) :
    ‖mulLinear hr hb a‖ ≤ M * ‖a‖ := by
  have hi := analytic_mul_bound (hr := hr) hM hb (representative_regular a) h
  rw [ofAnalytic_representative] at hi
  exact hi

def multiply (hr : 0 < r) (hb : RegularOn K r b) : A K ι hr →L[ℂ] A K ι hr :=
  (mulLinear hr hb).mkContinuous (has_bound hb).choose
    (mulLinear_bound (has_bound hb).choose_spec.1 hb (has_bound hb).choose_spec.2)

theorem ev_multiply (hb : RegularOn K r b) (a : A K ι hr)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) :
    ev K ι hr p (multiply hr hb a) = b p * ev K ι hr p a := by
  rw [ev_eq a hp]
  exact ev_ofAnalytic hr (hb.mul (representative_regular a)) hp

theorem multiply_function (hb : RegularOn K r b) (x : X K ι hr)
    {p : E × W ι} (hp : p ∈ K ×ˢ ball 0 r) :
    function ((multiply hr hb).completion x) p = b p * function x p := by
  refine Completion.induction_on x (isClosed_eq
    ((function_eval_continuous _).comp (multiply hr hb).completion.continuous)
    (continuous_const.mul (function_eval_continuous _))) ?_
  intro a
  rw [ContinuousLinearMap.completion_apply_coe,function_coe _ hp,function_coe _ hp,
    ← ev_eq _ hp,← ev_eq a hp]
  exact ev_multiply hb a hp

theorem formula_118 [CompactSpace ↥(closure U)] (hb : RegularOn (closure U) r b)
    (hM : 0 ≤ M) (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ M) (x : X (closure U) ι hr) :
    ‖(multiply hr hb).completion x‖ ≤ M * ‖x‖ :=
  bound_completion (multiply hr hb) (mulLinear_bound hM hb (closed_bound hr hb h)) x

theorem formula_118_sup [CompactSpace ↥(closure U)] (hb : RegularOn (closure U) r b)
    (hU : U.Nonempty) (x : X (closure U) ι hr) :
    ‖(multiply hr hb).completion x‖ ≤ (⨆ p : ↥(U ×ˢ ball 0 r), ‖b p.val‖) * ‖x‖ := by
  let F (p : ↥(U ×ˢ ball (0 : W ι) r)) := ‖b p.val‖
  obtain ⟨C,_,hC⟩ := has_bound hb
  have hF : BddAbove (range F) := ⟨C,Set.forall_mem_range.mpr fun p ↦
    hC p.val ⟨subset_closure p.property.1,ball_subset_closedBall p.property.2⟩⟩
  obtain ⟨z,hz⟩ := hU
  have h0 := le_ciSup hF ⟨(z,0),hz,mem_ball_self hr⟩
  exact formula_118 hb ((norm_nonneg _).trans h0) (fun p hp ↦ le_ciSup hF ⟨p,hp⟩) x

end ANNS.ChapterIII.Hardy
