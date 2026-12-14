module

public import ANNS.ChapterI.ProjectiveSeparation
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Tactic

/-! # The characteristic disk of complex projective space

Following Hatcher, Example 0.6 (the Appendix reference for I.7.16),
the characteristic map is z ↦ [z : sqrt(1 - norm(z)^2)]. Its restriction
to the open ball is the affine chart, via mathlib's unit-ball homeomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The standard last-coordinate affine slice identifies with E. -/
def productSlice : affineSlice (ContinuousLinearMap.snd ℂ E ℂ) ≃ₜ E where
  toFun v := v.val.1
  invFun z := ⟨(z,1), rfl⟩
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl v.property.symm
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart with nonzero last coordinate, in ordinary affine coordinates. -/
def productChart : chartDomain (ContinuousLinearMap.snd ℂ E ℂ) ≃ₜ E :=
  (affineChart _).trans productSlice

/-- The homogeneous vector on the upper hemisphere used for the cell attachment. -/
def diskVector (z : E) : E × ℂ := (z, (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ))

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem diskVector_ne_zero (z : E) : diskVector z ≠ 0 := by
  intro he
  have hz : z = 0 := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp [diskVector, hz] at hs

/-- The characteristic map is defined on the whole vector space and is continuous. -/
def characteristic (z : E) : ℙ ℂ (E × ℂ) :=
  Projectivization.mk ℂ (diskVector z) (diskVector_ne_zero z)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem continuous_characteristic : Continuous (characteristic (E := E)) := by
  apply Projectivization.continuous_mk
  unfold diskVector
  fun_prop

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem characteristic_mem_chart_iff (z : E) :
    characteristic z ∈ chartDomain (ContinuousLinearMap.snd ℂ E ℂ) ↔ z ∈ ball 0 1 := by
  rw [characteristic, mem_chartDomain_mk]
  change (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) ≠ 0 ↔ z ∈ ball 0 1
  rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero', mem_ball_zero_iff]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

/-- On the open ball the characteristic map has exactly the standard affine formula. -/
theorem productChart_characteristic (z : ball (0 : E) 1) :
    productChart (⟨characteristic z.val, (characteristic_mem_chart_iff z.val).mpr z.property⟩) =
      Homeomorph.unitBall.symm z := by
  change ((Real.sqrt (1 - ‖z.val‖ ^ 2) : ℂ)⁻¹ • z.val) = _
  rw [Homeomorph.unitBall_symm_apply]
  rw [← Complex.ofReal_inv]
  exact IsScalarTower.algebraMap_smul ℂ (Real.sqrt (1 - ‖z.val‖ ^ 2))⁻¹ z.val

/-- The open disk is homeomorphic to the complement of the projective hyperplane. -/
def openCellHomeomorph : ball (0 : E) 1 ≃ₜ chartDomain (ContinuousLinearMap.snd ℂ E ℂ) :=
  Homeomorph.unitBall.symm.trans productChart.symm

theorem openCellHomeomorph_apply (z : ball (0 : E) 1) :
    (openCellHomeomorph z).val = characteristic z.val := by
  have he : openCellHomeomorph z =
      ⟨characteristic z.val, (characteristic_mem_chart_iff z.val).mpr z.property⟩ := by
    apply productChart.injective
    change productChart (productChart.symm (Homeomorph.unitBall.symm z)) = _
    rw [Homeomorph.apply_symm_apply, productChart_characteristic]
  exact congrArg Subtype.val he

theorem characteristic_injOn_ball : InjOn (characteristic (E := E)) (ball 0 1) := by
  intro z hz w hw he
  have h : openCellHomeomorph (⟨z,hz⟩ : ball (0 : E) 1) =
      openCellHomeomorph (⟨w,hw⟩ : ball (0 : E) 1) := by
    apply Subtype.ext
    simpa only [openCellHomeomorph_apply] using he
  exact congrArg Subtype.val (openCellHomeomorph.injective h)

/-- Every projective point is represented by a point of the closed characteristic disk. -/
theorem characteristic_closedBall_surjective :
    Surjective (fun z : closedBall (0 : E) 1 ↦ characteristic z.val) := by
  intro p
  by_cases hp : p ∈ chartDomain (ContinuousLinearMap.snd ℂ E ℂ)
  · obtain ⟨z, hz⟩ := openCellHomeomorph.surjective (⟨p,hp⟩ : chartDomain _)
    refine ⟨⟨z.val, ball_subset_closedBall z.property⟩, ?_⟩
    exact (openCellHomeomorph_apply z).symm.trans (congrArg Subtype.val hz)
  · let v := p.rep
    have hv : v ≠ 0 := p.rep_ne_zero
    have hv2 : v.2 = 0 := not_not.mp hp
    have hv1 : v.1 ≠ 0 := by
      intro he
      exact hv (Prod.ext he hv2)
    let w : E := (‖v.1‖ : ℂ)⁻¹ • v.1
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr hv1]
    refine ⟨⟨w, by rw [mem_closedBall_zero_iff, hw]⟩, ?_⟩
    rw [← p.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(‖v.1‖ : ℂ)⁻¹, ?_⟩
    apply Prod.ext
    · rfl
    · change (‖v.1‖ : ℂ)⁻¹ * v.2 = (Real.sqrt (1 - ‖w‖ ^ 2) : ℂ)
      simp [hv2, hw]

/-- In finite dimension, the closed disk really gives the quotient topology. -/
theorem characteristic_isQuotientMap [FiniteDimensional ℂ E] :
    IsQuotientMap (fun z : closedBall (0 : E) 1 ↦ characteristic z.val) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  exact .of_surjective_continuous characteristic_closedBall_surjective
    (continuous_characteristic.comp continuous_subtypeVal)

end ANNS.Projective
