module

public import ANNSUedaBridge.ParabolicInverse

/-! # ANNS III.3.16. The coordinate -1/(ka w^k) and its increment. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Parabolic

/-- The constant specifying the k directions, d^k = -1/(ka). -/
def center (k : ℕ) (a : ℂ) := -1 / ((k:ℂ) * a)

/-- The approximate Fatou coordinate. Statements about it are always restricted to w ≠ 0. -/
def zeta (k : ℕ) (a w : ℂ) := center k a / w^k

theorem center_ne (hk : 0 < k) (ha : a ≠ 0) : center k a ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') ha)

theorem center_mul (hk : 0 < k) (ha : a ≠ 0) : center k a * a * (-(k:ℂ)) = 1 := by
  have h : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold center
  field_simp

def tailPower (k : ℕ) (w : ℂ) := ((1+w)^k)⁻¹

theorem tail_analytic (k : ℕ) : AnalyticAt ℂ (tailPower k) 0 :=
  ((analyticAt_const.add analyticAt_id).pow k).inv (by simp)

theorem tail_first (k : ℕ) : deriv (tailPower k) 0 = -(k:ℂ) := by
  have d := (((hasDerivAt_id' (0:ℂ)).const_add (1:ℂ)).pow k).inv
    (by simp)
  simpa [tailPower] using! d.deriv

theorem tail_eq (k : ℕ) (w : ℂ) :
    tailPower k w = 1 + w * dslope (tailPower k) 0 w := by
  rw [Jet.slope]
  have e : tailPower k 0 = 1 := by simp [tailPower]
  rw [e,add_sub_cancel]

end Parabolic
end
end ANNS.ChapterIII.Dynamics
