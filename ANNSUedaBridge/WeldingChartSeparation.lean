module

public import ANNSUedaBridge.WeldingChartSides

/-! # ANNS III.3.11. Uniform interior radii in a straightened chart. -/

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

/-- Quantitative separation, uniform for the upper half disc near the base
point. The factor is fixed before the point in the half disc is chosen. -/
theorem Straightens.separation (p : Straightens f F L x d) (q : JordanDisk f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 0, 0 < z.im →
      closedBall (F z) (c*z.im) ⊆ (filled f)ᶜ := by
  obtain ⟨K,U,hU,l⟩ := (p.smooth.of_le (m:=1) (by simp)).exists_lipschitzOnWith
  have hk : (0:ℝ) ≤ (K:ℝ) := K.coe_nonneg
  let c : ℝ := ((K:ℝ)+1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [p.left,p.forward.eventually hU,p.ball_near c (inter_mem hU (p.identify q))]
    with z e u b h y hy
  obtain ⟨i,j⟩ := b hy
  apply j.mpr
  have w : dist (L (F z)) (L y) ≤ (K:ℝ) * dist (F z) y := l.dist_le_mul _ u _ i
  rw [e,dist_comm (F z) y] at w
  have s := w.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hk)
  have t : (K:ℝ) * (c * z.im) < z.im := by
    rw [← mul_assoc]
    apply mul_lt_of_lt_one_left h
    rw [show c = ((K:ℝ)+1)⁻¹ from rfl,← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have a := s.trans_lt t
  rw [dist_eq_norm] at a
  have j := (Complex.im_le_norm (z - L y)).trans_lt a
  rw [Complex.sub_im] at j
  linarith

end Welding
end
end ANNS.ChapterIII.Dynamics
