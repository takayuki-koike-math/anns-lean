module

public import ANNSUedaBridge.BrjunoShortReturn

/-! # ANNS III.3.11–12. Brjuno's theorem from (255). -/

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

namespace Brjuno
open GenContFract Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

theorem gap_scale (h : Irrational θ) (n : ℕ) : Scale (gap (rot θ)) (denoms θ n) := by
  refine ⟨den_pos θ n,fun _ _ u _ => gap_sub (rot_norm _) u.le,?_⟩
  intro j hj hw
  have p := den_pos θ n
  apply le_trans _ (gap_lower θ j)
  have t := return_lower h n (round (j*θ)) hj hw
  convert mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 4) using 1
  field_simp
  ring

theorem returns (h : Irrational θ) : Returns (gap (rot θ)) (denoms θ) :=
  ⟨den_zero θ,den_one θ,gap_scale h,den_unbounded h⟩

end Brjuno

/-- Equation (255), starting at n=1 as in the book. Irrationality is imposed separately. -/
def IsBrjuno (θ : ℝ) : Prop :=
  Summable fun n : ℕ => Real.log (Brjuno.denoms θ (n+2)) / Brjuno.denoms θ (n+1)

theorem isBrjuno_iff (θ : ℝ) : IsBrjuno θ ↔ Brjuno.Condition (Brjuno.denoms θ) :=
  (Brjuno.condition_iff _).symm

open SmallCycles
variable {θ : ℝ} {μ : ℂ} {f : ℂ → ℂ}

/-- III.3.12 (Brjuno). The sufficient direction for all holomorphic germs, with
no arithmetic input apart from the continued-fraction sum in (255). -/
theorem remark_3_12_sufficient (h : Irrational θ) (hb : IsBrjuno θ)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hm : deriv f 0 = Complex.exp ((2 * Real.pi * θ:ℝ) * Complex.I)) :
    ∃ g, Linearizing f (rot θ) g ∧ ∀ k, Linearizing f (rot θ) k → k =ᶠ[𝓝 0] g := by
  rw [← rot_real] at hm
  exact (Brjuno.returns h).linearize ((isBrjuno_iff θ).mp hb) (rot_norm _) hf h0 hm

end
end ANNS.ChapterIII.Dynamics
