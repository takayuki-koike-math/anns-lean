module

public import ANNSUeda.Suspension.Displacement

/-! # ANNS IV.7. Unitary character of the normal transition on each overlap. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

def factor (p q : ℂ × ℂ) := S.μ ^ S.index p q

theorem factor_self (p : ℂ × ℂ) : S.factor p p = 1 := by
  rw [factor,S.index_self,zpow_zero]

theorem factor_mul (hp : p ∈ S.window) (hr : r ∈ S.window) (h : S.Related p q)
    (k : S.Related q r) : S.factor p q * S.factor q r = S.factor p r := by
  unfold factor
  rw [← zpow_add₀ (show S.μ ≠ 0 from S.germ.nonzero), S.index_add hp hr h k]

theorem factor_nonzero (p q : ℂ × ℂ) : S.factor p q ≠ 0 :=
  zpow_ne_zero _ S.germ.nonzero

theorem factor_norm (hu : ‖S.μ‖ = 1) (p q : ℂ × ℂ) : ‖S.factor p q‖ = 1 := by
  rw [factor,norm_zpow,hu,one_zpow]

theorem factor_up (h : q.1.im = p.1.im + S.τ.im) : S.factor p q = S.μ := by
  rw [factor,S.index_up h,zpow_one]

theorem factor_down (h : p.1.im = q.1.im + S.τ.im) : S.factor p q = S.μ⁻¹ := by
  rw [factor,S.index_down h,zpow_neg_one]

theorem factor_level (h : p.1.im = q.1.im) : S.factor p q = 1 := by
  rw [factor,S.index_zero h,zpow_zero]

def system (hu : ‖S.μ‖ = 1) : System S.center ℂ univ where
  toCover := S.cover
  transition a b x := S.factor (S.chart a x) (S.chart b x)
  locally_constant a b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have h := S.index_locally (a := a) (b := b) x.property.1 x.property.2
    filter_upwards [continuous_subtypeVal.continuousAt.eventually h] with y hy
    exact congrArg (fun n : ℤ => S.μ ^ n) hy
  unit_norm _ _ _ _ := S.factor_norm hu _ _
  cocycle _ _ _ _ h := S.factor_mul (S.chart_window h.1.1) (S.chart_window h.2)
    (S.chart_related h.1.1 h.1.2) (S.chart_related h.1.2 h.2)

theorem root_unit {m : ℕ} (hm : 0 < m) (h : S.μ ^ m = 1) : ‖S.μ‖ = 1 :=
  (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
    (by rw [← norm_pow,h,norm_one,one_pow])

theorem factor_root {m : ℕ} (h : S.μ ^ m = 1) (p q : ℂ × ℂ) : S.factor p q ^ m = 1 := by
  rw [factor, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,h,one_zpow]

end Data

end
end ANNS.ChapterIV.Suspension
