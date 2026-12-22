module

public import ANNSUedaBridge.WeldingInteriorDisk

/-! # ANNS III.3.11. The elementary boundary Schwarz lemma from III.2.176 and mathlib. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem radial_left : Tendsto Complex.ofReal (𝓝[<] (1:ℝ)) (𝓝[ball 0 1] (1:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  exact ht.2

theorem schwarz_boundary (a : DifferentiableOn ℂ P (ball 0 1)) (b : P 0 = 0)
    (j : MapsTo P (ball 0 1) (ball 0 1)) (v : F 1 ∈ rim)
    (e : F =ᶠ[𝓝[ball 0 1] 1] P) : ¬ HasDerivAt F 0 1 := by
  intro d
  have m : ball (0:ℂ) 1 ⊆ {(1:ℂ)}ᶜ := by
    rintro _ hz rfl
    simp at hz
  have h := (hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsWithin_mono _ m)
  have t := (h.comp radial_left).eventually (ball_mem_nhds _ zero_lt_one)
  obtain ⟨r,u,k,l⟩ := (t.and ((radial_left.eventually e).and
    (Ioo_mem_nhdsLT zero_lt_one))).exists
  have y : ‖(r:ℂ)‖ = r := by simp [abs_of_pos l.1]
  have s := Complex.norm_le_norm_of_mapsTo_ball a
    (j.mono_right ball_subset_closedBall) b (y.trans_lt l.2)
  have i : ‖(r:ℂ)-1‖ = 1-r := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr l.2),neg_sub]
  have w := mem_ball_zero_iff.mp u
  rw [comp_apply,slope_def_field,norm_div,k,i,div_lt_one (sub_pos.mpr l.2)] at w
  have p := norm_sub_norm_le (F 1) (P r)
  rw [show ‖F 1‖ = 1 from v,norm_sub_rev] at p
  linarith

end Welding
end
end ANNS.ChapterIII.Dynamics
