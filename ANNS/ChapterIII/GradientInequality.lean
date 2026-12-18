module

public import ANNS.ChapterIII.RealTransfer
public import ANNS.ChapterIII.OneVariableResolution
public import ANNS.ChapterIII.RealZeroEquation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # ANNS III.2.57. Łojasiewicz gradient inequality and holomorphic zero sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {f : E → ℝ} {a : E}

def Inequality (f : E → ℝ) (a : E) (Ω : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
    ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∀ x ∈ U, c * |f x - f a| ^ θ ≤ ‖fderiv ℝ f x‖

theorem open_set (ha : Ω ∈ 𝓝 a)
    (e : Estimate (𝓝 a) (fun y ↦ |f y - f a|) (fun y ↦ ‖fderiv ℝ f y‖)) :
    Inequality f a Ω := by
  obtain ⟨θ,hθ,C,hc,h⟩ := e
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (inter_mem ha h)
  exact ⟨U,ho,hx,fun _ hy ↦ (hu hy).1,C⁻¹,inv_pos.mpr hc,θ,hθ,
    fun _ hy ↦ (inv_mul_le_iff₀ hc).mpr (hu hy).2⟩

/-- No resolution input at a regular point. -/
theorem noncritical (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) (hn : fderiv ℝ f a ≠ 0) :
    Inequality f a Ω := by
  let b := ‖fderiv ℝ f a‖
  have hp : 0 < b := norm_pos_iff.mpr hn
  have hd := hf.fderiv.continuousAt.norm.eventually
    (Ioi_mem_nhds (show b/2 < ‖fderiv ℝ f a‖ from half_lt_self hp))
  have hu := (hf.continuousAt.sub continuousAt_const).abs.eventually
    (Iio_mem_nhds (show |f a - f a| < (1:ℝ) by simp))
  refine open_set ha ⟨1/2,⟨by norm_num,by norm_num⟩,(b/2)⁻¹,by positivity,?_⟩
  filter_upwards [hd,hu] with y hy hy'
  exact (Real.rpow_le_one (abs_nonneg _) (le_of_lt hy') (by norm_num)).trans
    ((le_inv_mul_iff₀ (half_pos hp)).mpr (by rw [mul_one]; exact le_of_lt hy))

theorem formula_164 [FiniteDimensional ℝ E] (res : PrincipalResolution (Module.finrank ℝ E))
    (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) : Inequality f a Ω :=
  open_set ha (shifted res hf)

theorem theorem_2_57 (res : PrincipalResolution m) {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ x ∈ U, c * |f x - f a| ^ θ ≤ ‖fderiv ℝ f x‖ :=
  formula_164 (by simpa using res) (ho.mem_nhds ha) (hf a ha)

theorem small_dimension [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 1)
    (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) : Inequality f a Ω :=
  formula_164 (low_dimension hd) ha hf

theorem real_line {Ω : Set ℝ} {f : ℝ → ℝ} {a : ℝ} (ha : Ω ∈ 𝓝 a)
    (hf : AnalyticAt ℝ f a) : Inequality f a Ω :=
  small_dimension (by simp) ha hf

open ComplexGeometry.RealEquation

theorem holomorphic_squares [FiniteDimensional ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (res : PrincipalResolution (Module.finrank ℝ E)) {g : Fin m → E → ℂ} (h : ∀ i, AnalyticAt ℂ (g i) a)
    (hz : ∀ i, g i a = 0) (ha : Ω ∈ 𝓝 a) :
    AnalyticAt ℝ (squares g) a ∧
      (∀ x, squares g x = 0 ↔ ∀ i, g i x = 0) ∧
      ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
        ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
          ∀ x ∈ U, c * |squares g x| ^ θ ≤ ‖fderiv ℝ (squares g) x‖ := by
  refine ⟨analytic h,fun _ ↦ zero_iff,?_⟩
  have e := formula_164 res ha (analytic h)
  simpa only [Inequality,zero_iff.mpr hz,sub_zero] using e

end ANNS.ChapterIII.Gradient
