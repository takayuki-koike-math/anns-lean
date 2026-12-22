module

public import ANNS.ChapterIII.PlanarRungeLiouville

/-! # ANNS III.2, p. 518. Rational approximation with all poles off the compact set. -/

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

def rational (K : Set ℂ) : Submodule ℂ C(K,ℂ) where
  carrier := {u | ∃ p q : Polynomial ℂ,∀ t : K,q.eval t.val ≠ 0 ∧
    u t = p.eval t.val / q.eval t.val}
  zero_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    rintro u v ⟨p,q,h⟩ ⟨P,Q,k⟩
    refine ⟨p*Q+P*q,q*Q,fun t => ?_⟩
    rw [eval_mul]
    refine ⟨mul_ne_zero (h t).1 (k t).1,?_⟩
    rw [ContinuousMap.add_apply,(h t).2,(k t).2,eval_add,eval_mul,eval_mul]
    field_simp [(h t).1,(k t).1]
  smul_mem' := by
    rintro c u ⟨p,q,h⟩
    refine ⟨C c * p,q,fun t => ⟨(h t).1,?_⟩⟩
    rw [ContinuousMap.smul_apply,(h t).2,smul_eq_mul,eval_mul,eval_C,mul_div_assoc]

theorem kernel_mem (hz : z ∉ K) : kernel K z ∈ rational K := by
  refine ⟨1,C z-X,fun t => ?_⟩
  rw [eval_sub,eval_C,eval_X,eval_one]
  exact ⟨sub_ne_zero.mpr (fun e => hz (mem_of_eq_of_mem e t.property)),eval hz _⟩

theorem approx [CompactSpace K] (hf : AnalyticOnNhd ℂ f K) (S : Submodule ℂ C(K,ℂ))
    (hk : ∀ z ∉ K,kernel K z ∈ S.topologicalClosure) (hr : 0 < r) :
    ∃ u ∈ S,∀ t : K, ‖f t.val - u t‖ < r := by
  obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp (show restrict hf ∈ _root_.closure (S : Set C(K,ℂ))
    from closure hf S hk) r hr
  rw [dist_eq_norm] at h
  exact ⟨u,hu,fun t => ((restrict hf - u).norm_coe_le_norm t).trans_lt h⟩

/-- Runge on an arbitrary compact subset of the plane. -/
theorem runge_rational (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (hr : 0 < r) :
    ∃ p q : Polynomial ℂ,∀ z ∈ K, q.eval z ≠ 0 ∧ ‖f z - p.eval z / q.eval z‖ < r := by
  let _ := isCompact_iff_compactSpace.mp hK
  obtain ⟨u,⟨p,q,h⟩,he⟩ := approx hf (rational K)
    (fun _ hz => (rational K).le_topologicalClosure (kernel_mem hz)) hr
  exact ⟨p,q,fun z hz => ⟨(h ⟨z,hz⟩).1,by rw [← (h ⟨z,hz⟩).2]; exact he ⟨z,hz⟩⟩⟩

end ANNS.ChapterIII.PlanarRunge
