module

public import ANNS.ChapterI.SmoothLocalInverse
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Smooth normal coordinates at a regular point, ANNS I.8.1

For maps on open subsets of normed spaces with finite-dimensional target,
surjectivity of the derivative produces actual local coordinates (f-f(a),z).
Both the chart and its inverse are smooth on their entire open domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff

namespace ANNS.SubmersionCoordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Smooth projection normal form, centered at the regular point and its image. -/
theorem exists_normalForm {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : E} (ha : a ∈ U)
    (hreg : Function.Surjective (fderiv ℝ f a)) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℝ f a).ker),
      a ∈ e.source ∧ e.source ⊆ U ∧ e a = 0 ∧
      (∀ x,(e x).1 = f x-f a) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let T := fderiv ℝ f a
  have hT : T.range = ⊤ := LinearMap.range_eq_top.mpr hreg
  have hker := T.ker_closedComplemented_of_finiteDimensional_range
  have hs := (hf.contDiffAt (hU.mem_nhds ha)).hasStrictFDerivAt_fderiv (by simp)
  let P := Classical.choose hker
  let φ : ImplicitFunctionData ℝ E F T.ker :=
    { leftFun := fun x ↦ f x-f a
      leftDeriv := T
      rightFun := fun x ↦ P (x-a)
      rightDeriv := P
      pt := a
      hasStrictFDerivAt_leftFun := hs.sub_const (f a)
      hasStrictFDerivAt_rightFun := P.comp_hasStrictFDerivAt ((hasStrictFDerivAt_id a).sub_const a)
      range_leftDeriv := hT
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hker)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hker) }
  have hfun : φ.prodFun = fun x ↦ (f x-f a,P (x-a)) :=
    funext (fun x ↦ φ.prodFun_apply x)
  have hφ : ContDiffOn ℝ ∞ φ.prodFun U := by
    rw [hfun]
    exact
      (hf.sub contDiffOn_const).prodMk
        ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn (s := U))
  have hinv : (fderiv ℝ φ.prodFun a).IsInvertible := φ.isInvertible_fderiv_prodFun
  obtain ⟨e,hae,heU,he,hce,hci⟩ := ANNS.SmoothLocalInverse.exists_coordinates
    hU hφ ha hinv
  refine ⟨e,hae,heU,?_,?_,hce,hci⟩
  · rw [he,hfun]
    simp
  · intro x
    rw [he,hfun]

/-- The level set is locally exactly the zero slice in the first coordinates. -/
theorem level_set_normalForm {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : E} (ha : a ∈ U)
    (hreg : Function.Surjective (fderiv ℝ f a)) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℝ f a).ker),
      a ∈ e.source ∧ e.source ⊆ U ∧ e a = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x,f x = f a ↔ (e x).1 = 0 := by
  obtain ⟨e,hae,hUe,he,hefst,hce,hci⟩ := exists_normalForm hU hf ha hreg
  exact ⟨e,hae,hUe,he,hce,hci,fun x ↦ by rw [hefst,sub_eq_zero]⟩

end ANNS.SubmersionCoordinates
