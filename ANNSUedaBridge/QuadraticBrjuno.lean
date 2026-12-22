module

public import ANNSUedaBridge.BrjunoDiophantine

/-! # ANNS III.3.12. The two standard quadratic families. -/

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

namespace Quadratic
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

/-- The polynomial Pθ in ANNS III.3.12. -/
def family (θ : ℝ) (w : ℂ) := rot θ * w + w^2

/-- The normalization used in [Mar, Theorem 3.1]. -/
def marmi (θ : ℝ) (z : ℂ) := rot θ * (z - z^2/2)

def Linearizable (θ : ℝ) : Prop := ∃ H, Linearizing (family θ) (rot θ) H

theorem zero (θ : ℝ) : family θ 0 = 0 := by simp [family]

theorem analytic (θ : ℝ) : AnalyticAt ℂ (family θ) 0 := by
  unfold family
  fun_prop

theorem first (θ : ℝ) : deriv (family θ) 0 = rot θ := by
  have a := ((hasDerivAt_id' (0:ℂ)).const_mul (rot θ)).add
    ((hasDerivAt_id' (0:ℂ)).pow 2)
  simpa using! a.deriv

theorem of_brjuno (h : Irrational θ) (hb : IsBrjuno θ) : Linearizable θ :=
  (remark_3_12_sufficient h hb (analytic θ) (zero θ)
    ((first θ).trans (rot_real θ))).imp fun _ w => w.1

theorem normalize (θ : ℝ) (w : ℂ) : marmi θ (-2 * w / rot θ) = -2 * family θ w / rot θ := by
  have h : rot θ ≠ 0 := norm_ne_zero_iff.mp (by rw [rot_norm]; norm_num)
  unfold marmi family
  field_simp
  ring

end Quadratic
end
end ANNS.ChapterIII.Dynamics
