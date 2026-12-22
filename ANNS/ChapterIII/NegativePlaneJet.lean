module

public import ANNS.ChapterIII.BoundaryNormal

/-! # ANNS §2.10. Removing the harmonic quadratic term of a negative planar jet -/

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

open ContinuousLinearMap

/-- The correction cancels the real harmonic part of the Taylor polynomial. -/
def correction (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℂ :=
  ⟨(T Complex.I Complex.I - T 1 1)/4,(T 1 Complex.I + T Complex.I 1)/4⟩

theorem correction_identity (T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (w : ℂ) :
    (2:ℝ)⁻¹ * T w w + (correction T * w^2).re =
      (T 1 1 + T Complex.I Complex.I)/4 * ‖w‖^2 := by
  have e : w.re • (1:ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im w
  have h : T w w = T (w.re • (1:ℂ) + w.im • Complex.I)
      (w.re • (1:ℂ) + w.im • Complex.I) := by rw [e]
  rw [h,Complex.sq_norm,Complex.normSq_apply]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,pow_two,Complex.mul_re,
    Complex.mul_im,correction]
  ring

theorem negative_correction {f : ℂ → ℝ}
    (k : ContDiffAt ℝ 2 f 0) (e : f 0 = 0) (d : fderiv ℝ f 0 = 0)
    (l : Δ f 0 < 0) :
    ∃ (c : ℂ) (ε : ℝ), 0 < ε ∧ ∀ᶠ w in 𝓝 0, f w + (c * w^2).re ≤ -ε * ‖w‖^2 := by
  let T := Plane.B f 0
  let ε := -Δ f 0 / 8
  have t : 0 < ε := by unfold ε; linarith
  refine ⟨correction T,ε,t,?_⟩
  filter_upwards [Plane.quadratic_estimate k t] with w hw
  have h := (abs_le.mp hw).2
  simp only [Plane.polynomial,e,d,zero_apply,zero_add,sub_zero] at h
  have a : T 1 1 + T Complex.I Complex.I = Δ f 0 := (laplacian_pair f 0).symm
  have b := correction_identity T w
  rw [a] at b
  change f w - (2:ℝ)⁻¹ * T w w ≤ ε * ‖w‖^2 at h
  unfold ε at *
  linarith

theorem tangent_derivative (h : ContDiffAt ℝ 2 ρ x) (k : u ∈ tangent ρ x) :
    fderiv ℝ (ρ ∘ line x u) 0 = 0 := by
  have e : line x u 0 = x := by simp [line]
  have d : DifferentiableAt ℝ ρ (line x u 0) := e.symm ▸ (h.differentiableAt (by norm_num))
  rw [(d.hasFDerivAt.comp _ (line_deriv x u 0)).fderiv]
  ext1 w
  change fderiv ℝ ρ (line x u 0) (w • u) = 0
  rw [e,← twice_real (h.differentiableAt (by norm_num)),map_smul,
    show del ρ x u = 0 from k,smul_zero]
  simp

theorem tangent_laplacian (h : ContDiffAt ℝ 2 ρ x) (u : H n) :
    form ρ x u u = ((Δ (ρ ∘ line x u) 0 / 4 : ℝ) : ℂ) := by
  have e : line x u 0 = x := by simp [line]
  have k : ContDiffAt ℝ 2 ρ (line x u 0) := by rw [e]; exact h
  rw [lap_line k,e,form_real_diag h]

end ANNS.ChapterIII.Cartan.Boundary
