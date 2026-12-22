module

public import ANNSUeda.Suspension.JetJump

/-! # ANNS IV.7. Period averaging kills the constant jump and proves the obstruction. -/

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
variable {k : ℕ}

namespace Higher
variable {S} (L : Higher S k) {i j : L.J}

open MeasureTheory

theorem parallelogram {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    s*S.τ+t ∈ S.strip := by
  apply S.contains
  · simpa using mul_nonneg hs.1 S.upper.le
  · simpa using mul_le_of_le_one_left S.upper.le hs.2

theorem average_period :
    (∫ t : ℝ in 0..1, L.coefficient (S.τ+t)) = ∫ t : ℝ in 0..1,L.coefficient t := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :=
    L.coefficient_hol (parallelogram (S := S) hs t)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      L.coefficient (s*S.τ+1) = L.coefficient (s*S.τ) :=
    L.horizontal_period (by simpa using parallelogram (S := S) hs 0)
      (by simpa using parallelogram (S := S) hs 1)
  simpa only [horizontal,zero_add] using move_horizontal hd hp

theorem integrable_shift (a : ℂ) (h : ∀ t : ℝ,a+t ∈ S.strip) :
    IntervalIntegrable (fun t : ℝ => L.coefficient (a+t)) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => L.coefficient (a+t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (L.coefficient_hol (h t)).continuousAt.comp
        (f := fun t : ℝ => a+t) (by fun_prop)
  exact hc.intervalIntegrable _ _

include L in
theorem obstruction {H : ℂ → ℂ} (hc : Jet.Contact S.f id k H) : H 0 = 0 := by
  have hu (t : ℝ) : S.τ+t ∈ S.strip := by
    simpa using parallelogram (S := S) (right_mem_Icc.mpr zero_le_one) t
  have hl (t : ℝ) : (t:ℂ) ∈ S.strip := by
    simpa using parallelogram (S := S) (left_mem_Icc.mpr zero_le_one) t
  have h1 := L.integrable_shift S.τ hu
  have h2 : IntervalIntegrable (fun t : ℝ => L.coefficient t) volume 0 1 := by
    simpa only [zero_add] using L.integrable_shift 0 (fun t => by simpa using hl t)
  have e : (∫ t : ℝ in 0..1, L.coefficient (S.τ+t) - L.coefficient t) =
      ∫ _t : ℝ in 0..1,(k.factorial:ℂ) * H 0 :=
    intervalIntegral.integral_congr (fun t _ => L.jump (hl t) (hu t) hc)
  rw [intervalIntegral.integral_sub h1 h2,L.average_period,sub_self,
    intervalIntegral.integral_const] at e
  have hh : (k.factorial:ℂ) * H 0 = 0 := by simpa using e.symm
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)

end Higher

end Data

end
end ANNS.ChapterIV.Suspension
