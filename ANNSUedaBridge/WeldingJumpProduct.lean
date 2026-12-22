module

public import ANNSUedaBridge.WeldingGreenJump

/-! # ANNS III.3.11. A continuous test preserves the zero-jump condition. -/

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

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

theorem track_plus (p : ℝ) : Tendsto (track p) (𝓝[>] 0) (𝓝 (p:ℂ)) :=
  (track_tendsto p).mono_left nhdsWithin_le_nhds

theorem track_minus (p : ℝ) :
    Tendsto (fun t => track p (-t)) (𝓝[>] (0:ℝ)) (𝓝 (p:ℂ)) :=
  (track_tendsto p).comp (by simpa using!
    ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).neg))

theorem NoJump.mul (i : NoJump f p) (m : D ∈ 𝓝 (p:ℂ))
    (b : ∀ z ∈ D, ‖f z‖ ≤ B) (c : Continuous F) : NoJump (f*F) p := by
  have t := (c.tendsto _).comp (track_plus p)
  have u := (c.tendsto _).comp (track_minus p)
  have v : Tendsto (fun r => f (track p (-r)) * (F (track p r) - F (track p (-r))))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun r => B * ‖F (track p r) - F (track p (-r))‖)
    · filter_upwards [(track_minus p).eventually m] with r hr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b _ hr) (norm_nonneg _)
    simpa using ((t.sub u).norm.const_mul B)
  unfold NoJump at i ⊢
  have q := (i.mul t).add v
  rw [zero_mul,zero_add] at q
  apply q.congr'
  filter_upwards with r
  simp only [comp_apply,Pi.mul_apply]
  ring

theorem test_jump (o : IsOpen D) (j : ∀ p : ℝ, (p:ℂ) ∈ D → NoJump f p)
    (b : ∀ z ∈ D, ‖f z‖ ≤ B) (c : Continuous F) (k : tsupport F ⊆ D) (p : ℝ) :
    NoJump (f*F) p := by
  by_cases h : (p:ℂ) ∈ D
  · exact (j p h).mul (o.mem_nhds h) b c
  have i := notMem_tsupport_iff_eventuallyEq.mp (show (p:ℂ) ∉ tsupport F from fun v => h (k v))
  apply tendsto_const_nhds.congr'
  filter_upwards [(track_plus p).eventually i,(track_minus p).eventually i] with r h₁ h₂
  simp only [Pi.mul_apply,h₁,h₂,Pi.zero_apply,mul_zero,sub_zero]

end Welding
end
end ANNS.ChapterIII.Dynamics
