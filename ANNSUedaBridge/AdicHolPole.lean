module

public import ANNSUedaBridge.AdicHolCommon

/-! # ANNS IV.2.20–24. A pole at 1/k rules out any holomorphic representative on a disc containing it -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

def denominator (k : ℕ) (z : ℂ) : ℂ := 1 - (k : ℂ) * z

theorem denominator_regular (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (denominator k) z :=
  analyticAt_const.sub (analyticAt_const.mul analyticAt_id)

theorem inverse_regular (k : ℕ) :
    AnalyticAt ℂ (fun z => (denominator k z)⁻¹) 0 :=
  (denominator_regular k _).inv (by simp [denominator])

def inverseGerm (k : ℕ) : O 0 := germ (inverse_regular k)

theorem no_disc (k : ℕ) (h : (0 : ℂ) ∈ U) (t : IsPreconnected (U : Set ℂ))
    (b : (k : ℂ)⁻¹ ∈ U) (p : 0 < k) : inverseGerm k ∉ (toGerm h).range := by
  rintro ⟨a,e⟩
  have g := (germ_eq (represented a 0 h) (inverse_regular k)).mp e
  have u : AnalyticOnNhd ℂ (fun z => denominator k z * extZero a.val z) U :=
    fun z hz => (denominator_regular k z).mul (represented a z hz)
  have v : (fun z => denominator k z * extZero a.val z) =ᶠ[𝓝 (0:ℂ)] fun _ => (1:ℂ) := by
    have s := (denominator_regular k 0).continuousAt.eventually_ne
      (show denominator k 0 ≠ 0 by simp [denominator])
    filter_upwards [g,s] with z hz l
    rw [hz,mul_inv_cancel₀ l]
  have x := u.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) t h v b
  have y : (k : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp [denominator,y] at x

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
