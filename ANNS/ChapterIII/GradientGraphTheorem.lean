module

public import ANNS.ChapterIII.GradientRatioEstimate

/-! # ANNS III.2.57. The real analytic Łojasiewicz gradient inequality in arbitrary dimension via the ratio space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII ComplexTangent Filter Set
open ANNS.ChapterIII.Gradient
open scoped Topology NNReal Classical
variable {n m k : ℕ}
open Complexification

theorem real_slice {f : R n → ℝ} {a : R n}
    (hf : AnalyticAt ℝ f a) (hz : f a = 0) :
    Estimate (𝓝 a) (fun x ↦ ‖f x‖) (fun x ↦ ‖fderiv ℝ f x‖) := by
  obtain ⟨F,hF,he⟩ := extend hf
  have hz' : F (includeReal n a) = 0 := by rw [he.self_of_nhds,hz,Complex.ofReal_zero]
  refine (GradientGraph.holomorphic hF hz').transfer (a := includeReal n) (includeReal n).continuous.continuousAt
    ?_ zero_lt_two (compare_near hf hF he)
  filter_upwards [he] with x hx
  rw [hx,Complex.norm_real]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {a : E} {Ω : Set E}

theorem local_real [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f a)
    (hz : f a = 0) : Estimate (𝓝 a) (fun y ↦ ‖f y‖) (fun y ↦ ‖fderiv ℝ f y‖) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have he : AnalyticAt ℝ (f ∘ e.symm) (e a) := by
    have h : AnalyticAt ℝ f (e.symm (e a)) := by simpa using hf
    exact h.comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt _)
  exact coordinates e hf (GradientGraph.real_slice he (by simpa using hz))

theorem shifted [FiniteDimensional ℝ E] (hf : AnalyticAt ℝ f a) :
    Estimate (𝓝 a) (fun x ↦ |f x - f a|) (fun x ↦ ‖fderiv ℝ f x‖) := by
  let g := fun x ↦ f x - f a
  have hg : AnalyticAt ℝ g a := hf.sub analyticAt_const
  obtain ⟨θ,hθ,C,hc,h⟩ := GradientGraph.local_real hg (sub_self (f a))
  refine ⟨θ,hθ,C,hc,?_⟩
  filter_upwards [hf.eventually_analyticAt,h] with x hx he
  have eq : fderiv ℝ g x = fderiv ℝ f x :=
    (hx.differentiableAt.hasFDerivAt.sub_const (f a)).fderiv
  rwa [eq,Real.norm_eq_abs] at he

theorem formula_164 [FiniteDimensional ℝ E]
    (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) : Inequality f a Ω :=
  open_set ha (GradientGraph.shifted hf)

/-- Formula (164) in the original Euclidean norm, including critical points. -/
theorem theorem_2_57 {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ x ∈ U, c * |f x - f a| ^ θ ≤ ‖fderiv ℝ f x‖ :=
  GradientGraph.formula_164 (ho.mem_nhds ha) (hf a ha)

open ComplexGeometry.RealEquation

theorem holomorphic_squares [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {g : Fin m → E → ℂ} (h : ∀ i, AnalyticAt ℂ (g i) a)
    (hz : ∀ i, g i a = 0) (ha : Ω ∈ 𝓝 a) :
    AnalyticAt ℝ (squares g) a ∧
      (∀ x, squares g x = 0 ↔ ∀ i, g i x = 0) ∧
      ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
        ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
          ∀ x ∈ U, c * |squares g x| ^ θ ≤ ‖fderiv ℝ (squares g) x‖ := by
  refine ⟨analytic h,fun _ ↦ zero_iff,?_⟩
  have e := GradientGraph.formula_164 ha (analytic h)
  simpa only [Inequality,zero_iff.mpr hz,sub_zero] using e

end ANNS.ChapterIII.GradientGraph

