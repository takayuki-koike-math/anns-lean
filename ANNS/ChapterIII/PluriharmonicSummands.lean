module

public import ANNS.ChapterIII.ClosedPluriharmonicForm

/-! # ANNS III.2.77. Holomorphic and antiholomorphic summands are equivalent to a primitive of the (1,0)-differential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x y : E} {U V : Set E} {f g h : E → ℂ} {n : ℕ}

theorem sub_D (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    D (f - g) x v = D f x v - D g x v := by
  simp only [D,fderiv_sub hf hg,sub_apply]
  ring

theorem AntiAt.smooth (h : AntiAt f x) : ContDiffAt ℝ ∞ f x := by
  have ht : AnalyticAt ℂ (fun z ↦ conj (f z)) x := h
  have hd : ContDiffAt ℝ ∞ (fun z ↦ conj (f z)) x := ht.contDiffAt.restrict_scalars ℝ
  simpa only [Function.comp_def,Complex.conjCLE_apply,starRingEnd_self_apply] using
    (conjCLE.contDiff.contDiffAt.comp x hd)

theorem AntiAt.zero (h : AntiAt f x) (v : E) : D f x v = 0 := by
  have hd := h.smooth.differentiableAt (by simp)
  apply (starRingEnd ℂ).injective
  rw [← Db_conj hd,map_zero]
  exact Db_holomorphic (AnalyticAt.differentiableAt h) v

theorem anti_of_zero [FiniteDimensional ℂ E] (ho : IsOpen U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) (he : ∀ z ∈ U, ∀ v, D f z v = 0) :
    ∀ z ∈ U, AntiAt f z := by
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn ho (f := fun z ↦ conj (f z))
  intro z hz
  apply (differentiable_of_Db (smooth_conj (hf z hz)) _).differentiableAt.differentiableWithinAt
  intro v
  rw [Db_conj (hf z hz),he z hz,map_zero]

theorem Primitive.remainder [FiniteDimensional ℂ E] (hg : Primitive U f g) (ho : IsOpen U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) :
    ∀ z ∈ U, AntiAt (f-g) z := by
  apply anti_of_zero ho (fun z hz ↦ (hf z hz).sub (hg z hz).differentiableAt)
  intro z hz v
  rw [sub_D (hf z hz) (hg z hz).differentiableAt,
    D_holomorphic (hg.complex hz).differentiableAt,(hg.complex hz).fderiv]
  exact sub_self _

theorem sum_derivative (hg : AnalyticAt ℂ g x) (hh : AntiAt h x)
    (he : f =ᶠ[𝓝 x] g + h) : HasFDerivAt g (form f x) x := by
  have hd := hg.differentiableAt
  have hq : form f x = (fderiv ℂ g x).restrictScalars ℝ := by
    ext v
    rw [form_apply,D_congr he,add_D (hd.restrictScalars ℝ)
      (hh.smooth.differentiableAt (by simp)),hh.zero,add_zero,D_holomorphic hd]
    rfl
  rw [hq]
  exact hd.hasFDerivAt.restrictScalars ℝ

end ANNS.ChapterIII.Pluriharmonic
