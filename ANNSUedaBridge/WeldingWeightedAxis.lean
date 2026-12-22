module

public import ANNSUedaBridge.WeldingWeightedJet

/-! # ANNS III.3.11. Extension by zero to the lower half plane. -/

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

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

theorem flat_derivative (m : z.im = 0) (e : f z = 0)
    (b : ∀ᶠ y in 𝓝 z, ‖f y‖ ≤ B * |y.im|^(n+1+1)) :
    HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro δ hδ
  have t : Tendsto (fun y : ℂ => B * |y.im|^(n+1)) (𝓝 z) (𝓝 0) := by
    simpa [m] using! (((Complex.continuous_im.tendsto z).abs.pow (n+1)).const_mul B)
  filter_upwards [b,t.eventually (gt_mem_nhds hδ)] with y l i
  simp only [e,zero_apply,sub_zero]
  have w : |y.im| ≤ ‖y-z‖ := by simpa [m] using (y-z).abs_im_le_norm
  rw [pow_succ,← mul_assoc] at l
  exact l.trans (mul_le_mul (le_of_lt i) w (abs_nonneg _) hδ.le)

theorem DiskControl.weight_zero (a : DiskControl h F c) (j n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), z.im = 0 →
      HasFDerivAt (weightedJet h F j (n+1)) (0 : ℂ →L[ℝ] ℂ) z := by
  obtain ⟨C,_,b⟩ := a.weight_bound j (n+1)
  filter_upwards [eventually_eventually_nhds.mpr b] with z l i
  exact flat_derivative i (by simp [weightedJet,upperCut,i]) l

theorem hol_derivatives (a : AnalyticAt ℂ h z) (j : ℕ) :
    AnalyticAt ℂ (iteratedDeriv j h) z := by
  induction j with
  | zero => simpa using a
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

end Welding
end
end ANNS.ChapterIII.Dynamics
