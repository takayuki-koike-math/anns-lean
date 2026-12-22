module

public import ANNS.ChapterIII.PlanarRungeRational

/-! # ANNS III.2, p. 518. Polynomial expansion of the resolvent at infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

open Polynomial

def polys (K : Set ℂ) : Submodule ℂ C(K,ℂ) where
  carrier := {u | ∃ p : Polynomial ℂ,∀ t : K,u t = p.eval t.val}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro u v ⟨p,h⟩ ⟨q,k⟩
    exact ⟨p+q,fun t => by rw [ContinuousMap.add_apply,h,k,eval_add]⟩
  smul_mem' := by
    rintro c u ⟨p,h⟩
    exact ⟨C c*p,fun t => by rw [ContinuousMap.smul_apply,h,smul_eq_mul,eval_mul,eval_C]⟩

theorem powers (K : Set ℂ) (n : ℕ) : coord K ^ n ∈ polys K :=
  ⟨X^n,fun t => by simp [coord]⟩

variable [CompactSpace K]

theorem large_out (hz : ‖coord K‖ < ‖z‖) : z ∉ K :=
  fun h => hz.not_ge ((coord K).norm_coe_le_norm ⟨z,h⟩)

theorem large (hz : ‖coord K‖ < ‖z‖) : kernel K z ∈ (polys K).topologicalClosure := by
  have h := (norm_nonneg _).trans_lt hz
  have hn := norm_pos_iff.mp h
  let R := z⁻¹ • coord K
  have ht : ‖R‖ < 1 := by
    rw [show R = z⁻¹ • coord K from rfl,norm_smul,norm_inv]
    exact (inv_mul_lt_iff₀ h).mpr (by rwa [mul_one])
  have hr : (1-R) * (z • kernel K z) = 1 := by
    unfold R
    rw [sub_mul,one_mul,smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hn,
      scale (large_out hz),add_sub_cancel_right]
  have he := left_inv_eq_right_inv (geom_series_mul_neg R ht) hr
  have hs : (∑' i : ℕ, R^i) ∈ (polys K).topologicalClosure := by
    apply (polys K).isClosed_topologicalClosure.mem_of_tendsto
      (summable_geometric_of_norm_lt_one ht).hasSum
    filter_upwards with s
    apply (polys K).le_topologicalClosure
    exact (polys K).sum_mem fun i _ => by
      rw [show R = z⁻¹ • coord K from rfl,smul_pow]
      exact (polys K).smul_mem _ (powers K i)
  rw [he] at hs
  simpa only [inv_smul_smul₀ hn] using (polys K).topologicalClosure.smul_mem z⁻¹ hs

end ANNS.ChapterIII.PlanarRunge
