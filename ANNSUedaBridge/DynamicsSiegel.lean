module

public import ANNSUedaBridge.SchroederSmallDivisors

/-! # ANNS III.3.10. Koenigs and Siegel linearization -/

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

variable {f g h : ℂ → ℂ} {a c z μ : ℂ} {m n d : ℕ}


open SmallCycles
variable {θ : ℝ}

/-- III.3.10(ii). The normalized analytic linearizer, unique as a germ.
The only arithmetic hypothesis is exactly Definition I.1.6. -/
theorem theorem_3_10_ii (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = μ) (hθ : ANNS.ChapterI.Diophantine θ)
    (he : μ = Complex.exp ((2 * Real.pi * θ:ℝ) * Complex.I)) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h := by
  rw [← rot_real] at he
  rw [he] at hd ⊢
  obtain ⟨_,v⟩ := Schroeder.divisors hθ
  exact v.linearize ha hz hd

/-- III.3.10. In case (i) the normalized iterates give the same
notion of solution as in the coefficient proof of case (ii). -/
theorem theorem_3_10 (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hd : deriv f 0 = μ)
    (hn : μ ≠ 0) (h : ‖μ‖ ≠ 1 ∨ ∃ θ : ℝ, ANNS.ChapterI.Diophantine θ ∧
      μ = Complex.exp ((2 * Real.pi * θ:ℝ) * Complex.I)) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h := by
  rcases h with h|⟨θ,hθ,he⟩
  · exact theorem_3_10_i ha hz hd hn h
  exact theorem_3_10_ii ha hz hd hθ he

theorem local_coordinate (u : Linearizing f μ h) :
    ∃ b : Germ, (b.e : ℂ → ℂ) = h :=
  Germ.represents u.analytic u.zero (u.first.trans_ne one_ne_zero)

end
end ANNS.ChapterIII.Dynamics
