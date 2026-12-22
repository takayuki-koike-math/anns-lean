module

public import ANNS.ChapterIII.PerezShear

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

/-- Subtract the area of the outer disk before taking the limit. -/
theorem cancel_disk {b E R x : ℝ} (hR : 0 < R)
    (h : (1 - (b/R^2)^2) * (R^2 + x) ≤ (R + E / R^2)^2) :
    (1 - (b/R^2)^2) * x ≤ 2*E/R + (E/R^2)^2 + (b/R)^2 := by
  have eq : (R + E / R^2)^2 - (1 - (b/R^2)^2)*R^2 =
      2*E/R + (E/R^2)^2 + (b/R)^2 := by
    field_simp
    ring
  rw [← eq]
  linarith only [h]

def weightedSum (a : ℕ → ℝ) (N : ℕ) (r : ℝ) :=
  ∑ n ∈ Finset.range N, a n / ((n:ℝ)+1) * (1/r^(2*n+2))

theorem partial_tendsto (a : ℕ → ℝ) (N : ℕ) :
    Tendsto (weightedSum a N) atTop (𝓝 0) := by
  unfold weightedSum
  have hl (n : ℕ) : Tendsto (fun r : ℝ => a n / ((n:ℝ)+1) * (1/r^(2*n+2))) atTop (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => 1/r^(2*n+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    simpa using hi.const_mul (a n / ((n:ℝ)+1))
  simpa using tendsto_finsetSum (Finset.range N) (fun n _ => hl n)

theorem annular_limit {a : ℕ → ℝ} {N : ℕ} {b E ρ : ℝ}
    (h : ∀ᶠ R : ℝ in atTop, (1 - (b/R^2)^2) *
      (R^2 + (weightedSum a N ρ - weightedSum a N R - ρ^2)) ≤ (R + E / R^2)^2) :
    weightedSum a N ρ ≤ ρ^2 := by
  have h₁ (x : ℝ) : Tendsto (fun R : ℝ => x/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ (x : ℝ) : Tendsto (fun R : ℝ => x/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have left := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((h₂ b).pow 2)).mul
    ((tendsto_const_nhds (x := weightedSum a N ρ) |>.sub (partial_tendsto a N)).sub
      (tendsto_const_nhds (x := ρ^2)))
  have right := ((h₁ (2*E)).add ((h₂ E).pow 2)).add ((h₁ b).pow 2)
  have aux := le_of_tendsto_of_tendsto left right
    ((h.and (eventually_gt_atTop 0)).mono fun _ he => cancel_disk he.2 he.1)
  simpa [sub_nonpos] using aux

theorem inner_limit (a : ℕ → ℝ) (N : ℕ)
    (h : ∀ ρ : ℝ, 1 < ρ → weightedSum a N ρ ≤ ρ^2) :
    (∑ n ∈ Finset.range N, a n / ((n:ℝ)+1)) ≤ 1 := by
  have hc : ContinuousAt (weightedSum a N) 1 := by
    unfold weightedSum
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro n _
    exact tendsto_const_nhds.mul (tendsto_const_nhds.div
      ((show Tendsto (fun r : ℝ => r) (𝓝 1) (𝓝 1) from tendsto_id).pow (2*n+2)) (by simp))
  have hh : ContinuousAt (fun r : ℝ => r^2) 1 := continuousAt_id.pow _
  have aux := le_of_tendsto_of_tendsto (hc.continuousWithinAt (s:=Ioi (1:ℝ)))
    (hh.continuousWithinAt (s:=Ioi (1:ℝ))) (eventually_mem_nhdsWithin.mono fun r hr => h r hr)
  simpa [weightedSum] using aux

end ANNS.ChapterIII.Dynamics.Perez.Area
