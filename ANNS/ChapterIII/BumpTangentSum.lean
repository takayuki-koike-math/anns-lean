module

public import ANNS.ChapterIII.BumpTangential
public import ANNS.ChapterIII.LeviFlat

/-! # ANNS III.2.158. Tangential Levi positivity for a sum by local division -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
open Hypersurface
variable {t r : ℝ}

variable {M : Set (H n)}

/-- Positivity on complex tangents survives multiplication by a positive
    factor. We keep the original complex tangent of III.1.12. -/
theorem tangential_scale (d : ContDiffAt ℝ 2 f x) (g₂ : ContDiffAt ℝ 2 g x)
    (z : f x = 0) (m : Tangential f x) {a : H n → ℝ} (p : 0 < a x)
    (h : ContDiffAt ℝ 1 a x) (e : ∀ᶠ y in 𝓝 x, g y = a y * f y) :
    Tangential g x := by
  have l := mini_exercise_1_12_ii (d.differentiableAt (by norm_num))
    (g₂.differentiableAt (by norm_num)) z (h.differentiableAt (by simp)) p.ne' e
  intro u hu ne
  rw [l.2.2] at hu
  have k := mini_exercise_1_12_iii d z h e hu hu
  rw [form_real_diag g₂,form_real_diag d,← Complex.ofReal_mul,Complex.ofReal_inj] at k
  rw [Chain.quad_real,k,← Chain.quad_real]
  exact mul_pos p (m _ hu ne)

/-- Division by one active local defining function is enough. On the
    negative side the weighted sum is bounded above by a fixed positive
    multiple of that term, so the factor cannot vanish at the point. -/
theorem tangential_sum (a : Defining.Defines M ⊤ f x) (l : Tangential f x)
    (d : ContDiffAt ℝ 2 g x) (u : ∀ᶠ y in 𝓝 x, y ∈ M → g y = 0)
    (c : ℝ) (p : 0 < c) (b : ∀ᶠ y in 𝓝 x, f y < 0 → g y ≤ c * f y) :
    fderiv ℝ g x ≠ 0 ∧ Tangential g x := by
  have h := smooth_defines a
  have f₂ : ContDiffAt ℝ 2 f x := h.regularity.self_of_nhds
  have e : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 := by
    filter_upwards [a.zeroSet,u] with y hy ty k using ty (hy.mpr k)
  obtain ⟨r,s,w⟩ := Defining.divide (k := 1) h.regularity
    (show Defining.Near 2 g x from d.eventually (by norm_num)) h.zero h.regular e
  have r₁ : ContDiffAt ℝ 1 r x := s.self_of_nhds
  have j : c ≤ r x := by
    by_contra! t
    have m : IsLocalMin f x := by
      filter_upwards [r₁.continuousAt.eventually (gt_mem_nhds t),w,b] with y hy wy by'
      show f x ≤ f y
      rw [h.zero]
      by_contra! neg
      exact (by' neg).not_gt (wy.symm ▸ mul_lt_mul_of_neg_right hy neg)
    exact h.regular m.fderiv_eq_zero
  have hp := p.trans_le j
  refine ⟨?_,tangential_scale f₂ d h.zero l hp r₁ w⟩
  rw [Defining.first_change (f₂.differentiableAt (by norm_num))
    (r₁.differentiableAt (by simp)) w h.zero]
  exact smul_ne_zero hp.ne' h.regular

end ANNS.ChapterIII.Bumping.Support
