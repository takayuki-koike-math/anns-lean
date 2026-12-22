module

public import ANNS.ChapterIII.NadelGrowthStrip

/-! # ANNS III.2.135. A single convex weight for both integrability conditions in (187) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.Multiplier.Growth

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {ρ : X → ℝ} {f g : X → ℝ} {χ : ℝ → ℝ}

def charge (μ : Measure X) (ρ f : X → ℝ) (n : ℕ) : ℝ :=
  ∫ x in strip ρ n, ‖f x‖ ∂μ

theorem damped (hρ : Continuous ρ) (hk : ∀ c : ℝ, IsCompact (closure {x | ρ x < c}))
    (hp : ∀ x, 1 ≤ ρ x) (hf : LocallyIntegrable f μ) (hχ : Shape χ)
    (hd : ∀ n : ℕ, 0 < n → charge μ ρ f n + n ≤ χ n) :
    Integrable (fun x => Real.exp (-χ (ρ x)) * f x) μ := by
  have H (n : ℕ) := local_strip hρ hχ n (integrable_strip hf hk n)
  rw [← integrableOn_univ,← cover hp]
  refine integrableOn_iUnion_of_summable_integral_norm (fun n => H (n+1)) ?_
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    Real.summable_exp_neg_nat
  intro n
  have hf' := integrable_strip hf hk (n+1)
  let m := n+1
  calc
    _ ≤ ∫ x in strip ρ m, Real.exp (-χ m) * ‖f x‖ ∂μ := by
      apply integral_mono_ae (H m).norm (hf'.norm.const_mul _)
      filter_upwards [bound_strip (μ := μ) hρ hχ m] with x hx
      change ‖Real.exp (-χ (ρ x)) * f x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = Real.exp (-χ m) * charge μ ρ f m := integral_const_mul _ _
    _ ≤ Real.exp (-(m : ℝ)) := limit_strip (hd m (Nat.succ_pos _))
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_succ n)))

/-- Apply I.4.11(i) to the larger of the two masses on each unit strip.
    The base measure can have infinite total mass. -/
theorem both (hρ : Continuous ρ) (hk : ∀ c : ℝ, IsCompact (closure {x | ρ x < c}))
    (hp : ∀ x, 1 ≤ ρ x) (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) :
    ∃ χ, Shape χ ∧ Integrable (fun x => Real.exp (-χ (ρ x)) * f x) μ ∧
      Integrable (fun x => Real.exp (-χ (ρ x)) * g x) μ := by
  let y := fun n : ℕ => max (charge μ ρ f n) (charge μ ρ g n) + n
  obtain ⟨χ,c,d,i,j⟩ := ANNS.ChapterI.mini_exercise_4_11_i y
  have a : Shape χ := ⟨c,i,j⟩
  exact ⟨χ,a,damped hρ hk hp hf a fun n hn =>
    (add_le_add_left (le_max_left _ _) _).trans (d n hn).le,
    damped hρ hk hp hg a fun n hn =>
      (add_le_add_left (le_max_right _ _) _).trans (d n hn).le⟩

end ANNS.ChapterIII.ComplexGeometry.Multiplier.Growth
