module

public import ANNS.ChapterIII.DiscLeviForm

/-! # ANNS §2.10. A complex normal and a uniform real normal derivative estimate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

theorem twice_real (h : DifferentiableAt ℝ ρ x) (u : H n) :
    2 * (del ρ x u).re = fderiv ℝ ρ x u := by
  rw [partial_eq h,Complex.div_ofNat_re,Complex.sub_re,Complex.I_mul_re,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem Side.normal (a : Side Ω ρ x) :
    ∃ u : H n, ∀ t : ℂ, fderiv ℝ ρ x (t • u) = t.re := by
  let h := a.smooth.differentiableAt (by norm_num)
  obtain ⟨v,b⟩ := DFunLike.ne_iff.mp a.defines.regular
  have d : del ρ x v ≠ 0 := by
    intro j
    apply b
    rw [← twice_real h,j]
    simp
  refine ⟨((2 * del ρ x v)⁻¹ : ℂ) • v,fun t => ?_⟩
  rw [← twice_real h,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show t * ((2 * del ρ x v)⁻¹ * del ρ x v) = t / 2 by field_simp,Complex.div_ofNat_re]
  ring

theorem Side.outward (a : Side Ω ρ x) :
    ∃ u : H n, fderiv ℝ ρ x u = 1 := by
  obtain ⟨u,j⟩ := a.normal
  exact ⟨u,by simpa using j 1⟩

theorem Side.difference_estimate (a : Side Ω ρ x) (e : 0 < ε) :
    ∀ᶠ y : H n × H n in 𝓝 (x,x),
      |ρ y.1 - ρ y.2 - fderiv ℝ ρ x (y.1-y.2)| ≤ ε * ‖y.1-y.2‖ := by
  have t := a.smooth.hasStrictFDerivAt
    (a.smooth.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  simpa only [Real.norm_eq_abs] using t.isLittleO.def e

theorem Side.normal_growth (a : Side Ω ρ x) (d : fderiv ℝ ρ x u = 1) :
    ∀ᶠ p : H n × ℝ in 𝓝 (x,0), 0 ≤ p.2 →
      p.2 / 2 ≤ ρ (p.1 + p.2 • u) - ρ p.1 := by
  have p : 0 < ‖u‖ := norm_pos_iff.mpr (by
    rintro rfl
    simp at d)
  have t : Tendsto (fun y : H n × ℝ => (y.1 + y.2 • u,y.1)) (𝓝 (x,0)) (𝓝 (x,x)) := by
    have c : Continuous (fun y : H n × ℝ => (y.1 + y.2 • u,y.1)) := by fun_prop
    simpa using c.tendsto (x,0)
  filter_upwards [t.eventually (a.difference_estimate
    (show 0 < (1/2)/‖u‖ by positivity))] with y hy l
  simp only [add_sub_cancel_left,map_smul,d,smul_eq_mul,mul_one,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg l] at hy
  rw [show 1 / 2 / ‖u‖ * (y.2 * ‖u‖) = y.2/2 by field_simp] at hy
  linarith [(abs_le.mp hy).1]

end ANNS.ChapterIII.Cartan.Boundary

