module

public import ANNSUeda.Suspension.FlatJetShift

/-! # ANNS IV.7. The weighted period relation forces the return germ to be tangent through this order. -/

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

namespace FlatJet
variable {S} (L : FlatJet S k) {i j : L.J}

open MeasureTheory

def mean (r : ℕ) := ∫ t : ℝ in 0..1,L.coefficient r t

theorem across_mean (r : ℕ) :
    (∫ t : ℝ in 0..1, L.coefficient r (S.τ+t)) = L.mean r := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :=
    L.coefficient_hol r (Higher.parallelogram (S := S) hs t)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      L.coefficient r (s*S.τ+1) = L.coefficient r (s*S.τ) :=
    L.period r (by simpa using Higher.parallelogram (S := S) hs 0)
      (by simpa using Higher.parallelogram (S := S) hs 1)
  simpa only [horizontal,mean,zero_add] using move_horizontal hd hp

theorem mean_iterate (q : ℕ) : L.mean q = S.μ^q * L.mean 0 := by
  induction q with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc,← ih,← L.across_mean r,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact L.shift r (Solution.real_mem S t)
      (by simpa using Higher.parallelogram (S := S) (right_mem_Icc.mpr zero_le_one) t)

theorem integrable (r : ℕ) :
    IntervalIntegrable (fun t : ℝ => L.coefficient r t) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => L.coefficient r t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (L.coefficient_hol r (Solution.real_mem S t)).continuousAt.comp (f := fun t : ℝ => (t:ℂ))
        (by fun_prop)
  exact hc.intervalIntegrable _ _

include L in
theorem obstruction {q : ℕ} (hm : S.μ^q = 1) {H : ℂ → ℂ}
    (h : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id k H) : H 0 = 0 := by
  have e : (∫ t : ℝ in 0..1, L.coefficient q t - L.coefficient 0 t) =
      ∫ _t : ℝ in 0..1,(k.factorial:ℂ) * H 0 :=
    intervalIntegral.integral_congr (fun t _ => L.jump (Solution.real_mem S t) h)
  rw [intervalIntegral.integral_sub (L.integrable q) (L.integrable 0),
    intervalIntegral.integral_const] at e
  have hg := L.mean_iterate q
  rw [hm,one_mul] at hg
  unfold mean at hg
  rw [hg,sub_self] at e
  have hh : (k.factorial:ℂ) * H 0 = 0 := by simpa using e.symm
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)

end FlatJet

end Data

end
end ANNS.ChapterIV.Suspension
