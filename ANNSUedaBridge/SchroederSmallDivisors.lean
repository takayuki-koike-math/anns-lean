module

public import ANNSUedaBridge.SchroederDiophantine

/-! # ANNS III.3.10(ii). Verifying the two majorant hypotheses with no additional arithmetic input -/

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

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


variable {e : ℕ → ℝ} {α R M : ℝ}

open SmallCycles
variable {θ : ℝ}

theorem absorb {C τ : ℝ} (hc : 0 < C) (ht : 1 < τ) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 0 < n → (2 * (n:ℝ)) ^ (-α) ≤ C / n^τ := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C⁻¹ (by norm_num : (1:ℝ) < 2)
  let α := max τ (m:ℝ)
  have hτ : τ ≤ α := le_max_left _ _
  have hv : C⁻¹ ≤ (2:ℝ)^α := by
    refine hm.le.trans ?_
    rw [← Real.rpow_natCast (2:ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  refine ⟨α,zero_lt_one.trans (ht.trans_le hτ),fun n hn => ?_⟩
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by positivity : (0:ℝ) ≤ n),← div_eq_mul_inv]
  have hh := one_div_le_one_div_of_le (inv_pos.mpr hc) hv
  rw [one_div,one_div,inv_inv] at hh
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans
    (div_le_div_of_nonneg_left hc.le (by positivity) (Real.rpow_le_rpow_of_exponent_le hx hτ))

theorem divisors (h : ANNS.ChapterI.Diophantine θ) :
    ∃ α, Divisors (rot θ) (gap (rot θ)) α := by
  obtain ⟨C,τ,hc,ht,hw⟩ := gap_diophantine h
  obtain ⟨α,hp,hv⟩ := absorb hc ht
  refine ⟨α,hp,fun n hn => lt_of_lt_of_le ?_ (hw n hn),
    fun n hn => (hv n hn).trans (hw n hn),
    fun _ _ h _ => gap_sub (rot_norm _) h.le,
    fun _ h => (gap_eq (rot_norm _) h).le⟩
  positivity

end Schroeder

end
end ANNS.ChapterIII.Dynamics
