module

public import ANNSUedaBridge.CylinderStraightening
public import Mathlib.Analysis.Fourier.AddCircle

/-! # ANNS III.3.12. A summable majorant uniform in the circumference. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


def mass (A : ℝ) (n : ℤ) : ℝ := A / ((A + |(n:ℝ)|) * (A + |(n:ℝ)| + 1))

theorem mass_nonneg (h : 0 < A) (n : ℤ) : 0 ≤ mass A n := by
  unfold mass
  positivity

theorem mass_series (h : 0 < A) :
    HasSum (mass A) (1 + 1 - mass A 0) := by
  have ht : HasSum (fun n : ℕ => mass A n) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => mass_nonneg h _)]
    have he (m : ℕ) : ∑ n ∈ Finset.range m, mass A n = 1 - A/(A+m) := by
      induction m with
      | zero => simp [h.ne']
      | succ m ih =>
        rw [Finset.sum_range_succ,ih,mass,Nat.cast_succ,Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg _),← add_assoc A]
        field_simp
        ring
    simp_rw [he]
    have hv : Tendsto (fun n : ℕ => A + (n:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := A) hv)
  exact HasSum.of_nat_of_neg ht (by simpa [mass] using ht)

theorem mass_scale (h : 0 < A) (hm : 0 ≤ M) :
    Summable (fun i => 8*M*mass A i) ∧ ∑' i, 8*M*mass A i ≤ 16*M := by
  have t := (mass_series h).mul_left (8*M)
  refine ⟨t.summable,t.tsum_eq.trans_le ?_⟩
  nlinarith only [mul_nonneg hm (mass_nonneg h 0)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
