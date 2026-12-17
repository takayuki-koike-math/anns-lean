module

public import ANNS.ChapterIII.CurveChart

/-! # ANNS III.1.15. The normal form in the complex plane, in scalar notation -/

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

def axis : ℝ →L[ℝ] Base 0 :=
  (0 : ℝ →L[ℝ] H 0).prod (ContinuousLinearMap.id ℝ ℝ)

theorem axis_base (z : ℂ) : base 0 (plane.symm z) = axis z.re :=
  Prod.ext (Subsingleton.elim _ _) rfl

theorem axis_size (t : ℝ) : sizeSq (axis t) = |t| ^ 2 := by
  simp [axis,sizeSq]

theorem axis_cube (t : ℝ) : sizeSq (axis t) ^ (3/2:ℝ) = |t| ^ 3 := by
  rw [axis_size,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg t)]
  norm_num

theorem remark_1_15 (hr : Defines M 2 ρ p) :
    ∃ (u : ℂ) (τ : ℝ) (b : ℂ) (Φ : OpenPartialHomeomorph ℂ ℂ) (R : ℝ → ℝ),
      ‖u‖ = 1 ∧ 0 < τ ∧ (∀ z, Φ z = p + τ * u * z + b * z^2) ∧
      0 ∈ Φ.source ∧ AnalyticOnNhd ℂ Φ Φ.source ∧ AnalyticOnNhd ℂ Φ.symm Φ.target ∧
      (∀ᶠ z in 𝓝 0, Φ z ∈ M ↔ z.im = R z.re) ∧ ContDiffAt ℝ 2 R 0 ∧
      R =o[𝓝 0] (fun t : ℝ ↦ |t|^2) ∧
      (ContDiffAt ℝ 3 ρ p → ContDiffAt ℝ 3 R 0 ∧ R =O[𝓝 0] fun t : ℝ ↦ |t|^3) := by
  obtain ⟨r,_,U,τ,b,Φ,R,h⟩ := lemma_1_14_exists (m := 0) (curve_defines hr)
  obtain ⟨hs,hf,hg⟩ := planeChart_data h.source h.holomorphic h.inverse
  have ht : Tendsto axis (𝓝 0) (𝓝 0) := by simpa using axis.continuous.tendsto 0
  refine ⟨U.val 0 0,τ,b 0 0 0,planeChart Φ,R ∘ axis,unitary_one U,h.pos,?_,hs,hf,hg,?_,?_,?_,?_⟩
  · intro z
    rw [planeChart_apply,plane_apply,h.coordinates]
    simp [plane_symm,show Fin.last 0 = 0 from rfl,pow_two,mul_assoc]
  · have he : Tendsto plane.symm (𝓝 0) (𝓝 0) := by simpa using plane.symm.continuous.tendsto 0
    filter_upwards [he.eventually h.equation.graph] with z hz
    rw [planeChart_apply]
    simpa [Set.mem_preimage,model,axis_base,height_apply,plane_symm] using hz
  · exact (show ContDiffAt ℝ 2 R (axis 0) by simpa using h.equation.smooth).comp 0
      axis.contDiff.contDiffAt
  · simpa only [Function.comp_def,axis_size] using h.equation.remainder.comp_tendsto ht
  · intro hc
    obtain ⟨hs',hb⟩ := h.equation.cubic (curve_pull hc)
    have hh : ContDiffAt ℝ 3 R (axis 0) := by simpa
    exact ⟨hh.comp 0 axis.contDiff.contDiffAt,by
      simpa only [Function.comp_def,axis_cube] using hb.comp_tendsto ht⟩

end ANNS.ChapterIII.Hypersurface
