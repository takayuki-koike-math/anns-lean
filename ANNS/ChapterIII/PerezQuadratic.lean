module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # ANNS III.3.18. A concrete sequence of real quadratic irrational angles -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Irrationality together with a monic quadratic relation over ℚ. -/
def RealQuadratic (θ : ℝ) : Prop :=
  Irrational θ ∧ ∃ b c : ℚ, θ ^ 2 + b * θ + c = 0

theorem real_quadratic_sqrt_two (q : ℚ) : RealQuadratic ((q : ℝ) + Real.sqrt 2) := by
  refine ⟨irrational_sqrt_two.ratCast_add _, -2*q, q^2 - 2, ?_⟩
  push_cast
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem quadratic_angles (θ : ℝ) :
    ∃ β : ℕ → ℝ, (∀ i, RealQuadratic (β i)) ∧ Tendsto β atTop (𝓝 θ) := by
  have h : θ - Real.sqrt 2 ∈ closure (range (fun q : ℚ => (q : ℝ))) :=
    Rat.denseRange_cast _
  obtain ⟨a,hq,ha⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨fun i => a i + Real.sqrt 2, ?_, ?_⟩
  · intro i
    obtain ⟨q,hq'⟩ := hq i
    change RealQuadratic (a i + Real.sqrt 2)
    rw [← hq']
    exact real_quadratic_sqrt_two q
  · simpa only [sub_add_cancel] using ha.add_const (Real.sqrt 2)

def multiplier (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

theorem multiplier_ne_zero (θ : ℝ) : multiplier θ ≠ 0 := Complex.exp_ne_zero _

theorem multiplier_sub (β θ : ℝ) : multiplier (β-θ) * multiplier θ = multiplier β := by
  unfold multiplier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tendsto_rotations {θ : ℝ} {β : ℕ → ℝ} (h : Tendsto β atTop (𝓝 θ)) :
    Tendsto (fun i => multiplier (β i - θ)) atTop (𝓝 1) := by
  have hc : Continuous multiplier := by unfold multiplier; fun_prop
  simpa only [sub_self,show multiplier 0 = 1 by simp [multiplier]]
    using! (hc.tendsto _).comp (h.sub_const θ)

end ANNS.ChapterIII.Dynamics.Perez