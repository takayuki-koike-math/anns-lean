module

public import ANNSUedaBridge.BrjunoIntegral

/-! # ANNS III.3.12. A determinant test for short returns. -/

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

theorem separation (h : Irrational θ) (n : ℕ) {k : ℕ} (m : ℤ)
    (hk : 0 < k) (hu : (k:ℝ) < denoms θ n) :
    1 ≤ |k * (GenContFract.of θ).nums n - m * denoms θ n| := by
  obtain ⟨p,q,u,v⟩ := integral h n
  have nz : (k:ℝ) * (GenContFract.of θ).nums n - m * denoms θ n ≠ 0 := by
    intro he
    obtain ⟨a,b,ha,hb⟩ := integral h (n+1)
    have det : (GenContFract.of θ).nums n * denoms θ (n+1) -
        denoms θ n * (GenContFract.of θ).nums (n+1) = (-1)^(n+1) :=
      (SimpContFract.of θ).determinant (infinite h n)
    have t : denoms θ n * ((m*b-k*a:ℤ):ℝ) = k * (-1:ℝ)^(n+1) := by
      rw [← det,ha,hb]
      push_cast
      linear_combination -(b:ℝ) * he
    have eqn := congrArg abs t
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg
      (den_pos θ n).le,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at eqn
    have hne : m*b-k*a ≠ (0:ℤ) := by
      intro hc
      rw [hc,Int.cast_zero,abs_zero,mul_zero] at eqn
      exact (Nat.cast_pos.mpr hk : (0:ℝ) < k).ne eqn
    have hw : (1:ℝ) ≤ |((m*b-k*a:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact hu.not_ge (eqn ▸ le_mul_of_one_le_right (den_pos θ n).le hw)
  rw [u,v] at nz ⊢
  have w : (k:ℤ)*p-m*q ≠ 0 := by exact_mod_cast nz
  exact_mod_cast Int.one_le_abs w

end Brjuno
end
end ANNS.ChapterIII.Dynamics
