module

public import ANNS.ChapterIII.CurveTangent

/-! # ANNS III.1.15. Transport between one complex coordinate and the complex plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {ρ : ℂ → ℝ} {M : Set ℂ} {p : ℂ}

def plane : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

theorem plane_apply (w : H 1) : plane w = w 0 := rfl
theorem plane_symm (z : ℂ) (i : Fin 1) : plane.symm z i = z := rfl

theorem curve_pull {k : ℕ∞ω} (hr : ContDiffAt ℝ k ρ p) :
    ContDiffAt ℝ k (ρ ∘ plane) (plane.symm p) := by
  refine ContDiffAt.comp _ ?_ (show ContDiffAt ℝ k plane (plane.symm p) from (plane.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt)
  rwa [ContinuousLinearEquiv.apply_symm_apply]

theorem curve_defines (hr : Defines M 2 ρ p) :
    Defines (plane ⁻¹' M) 2 (ρ ∘ plane) (plane.symm p) := by
  have hf : ContDiffAt ℝ 2 ρ p := Filter.Eventually.self_of_nhds hr.regularity
  have hc : Tendsto plane (𝓝 (plane.symm p)) (𝓝 p) := by
    simpa using (plane.continuous.tendsto (plane.symm p))
  refine ⟨by simpa using hr.mem,(curve_pull hf).eventually (by simp),hc.eventually hr.zeroSet,?_⟩
  let L := (plane.toContinuousLinearMap.restrictScalars ℝ)
  have h : (fderiv ℝ (ρ ∘ plane) (plane.symm p)) = (fderiv ℝ ρ p).comp L := by
    have hd : DifferentiableAt ℝ ρ (L (plane.symm p)) := by
      change DifferentiableAt ℝ ρ (plane (plane.symm p))
      simpa using hf.differentiableAt (by norm_num)
    have he := (hd.hasFDerivAt.comp (plane.symm p) L.hasFDerivAt).fderiv
    rw [show L (plane.symm p) = p from plane.apply_symm_apply p] at he
    exact he
  intro he
  rw [h] at he
  apply hr.regular
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun he (plane.symm v)
  rw [ContinuousLinearMap.comp_apply,show L (plane.symm v) = v from plane.apply_symm_apply v] at hv
  exact hv

def planeChart (Φ : OpenPartialHomeomorph (H 1) (H 1)) : OpenPartialHomeomorph ℂ ℂ :=
  (plane.symm.toHomeomorph.toOpenPartialHomeomorph.trans Φ).trans
    plane.toHomeomorph.toOpenPartialHomeomorph

theorem planeChart_apply (Φ : OpenPartialHomeomorph (H 1) (H 1)) (z : ℂ) :
    planeChart Φ z = plane (Φ (plane.symm z)) := rfl

theorem planeChart_data {Φ : OpenPartialHomeomorph (H 1) (H 1)} (hs : 0 ∈ Φ.source)
    (hf : AnalyticOnNhd ℂ Φ Φ.source) (hg : AnalyticOnNhd ℂ Φ.symm Φ.target) :
    0 ∈ (planeChart Φ).source ∧ AnalyticOnNhd ℂ (planeChart Φ) (planeChart Φ).source ∧
      AnalyticOnNhd ℂ (planeChart Φ).symm (planeChart Φ).target := by
  refine ⟨⟨⟨mem_univ _,?_⟩,mem_univ _⟩,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
  · change plane.symm 0 ∈ Φ.source
    rwa [map_zero]
  · exact (plane.analyticAt _).comp ((hf (plane.symm z) hz.1.2).comp (plane.symm.analyticAt z))
  · exact (plane.analyticAt _).comp ((hg (plane.symm z) hz.2.1).comp (plane.symm.analyticAt z))

theorem unitary_one (U : unitaryGroup (Fin 1) ℂ) : ‖U.val 0 0‖ = 1 := by
  have e : U.valᴴ * U.val = 1 := U.property.1
  have h := congrArg (fun A : Mat 1 ↦ ‖A 0 0‖) e
  simp [Matrix.mul_apply,← pow_two] at h
  exact h.resolve_right (by linarith [norm_nonneg (U.val 0 0)])

end ANNS.ChapterIII.Hypersurface
