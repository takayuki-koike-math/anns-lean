module

public import ANNSUedaBridge.TorsionJets

/-! # ANNS IV.3.4. The functional with coefficients 1/k! -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

theorem majorize (a : ℕ → ℂ) {M R : ℝ} (h : ∀ n,‖a n‖ ≤ M * R^n) (n : ℕ) :
    ‖a n / (n.factorial : ℂ)‖ ≤ M * (R^n / (n.factorial : ℝ)) := by
  rw [norm_div,Complex.norm_natCast,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem summable_factorial (x : O hm) :
    Summable fun n => formal hm x n / (n.factorial:ℂ) := by
  obtain ⟨M,R,_,h⟩ := exponential_bound hm x
  exact ((Real.summable_pow_div_factorial R).mul_left M).of_norm_bounded
    (majorize _ h)

/-- The functional used after equation (288) to distinguish the two topologies. -/
def factorialFunctional : O hm →ₗ[ℂ] ℂ where
  toFun x := ∑' n,formal hm x n / (n.factorial:ℂ)
  map_add' x y := by
    simp only [map_add,Pi.add_apply,add_div]
    exact (summable_factorial hm x).tsum_add (summable_factorial hm y)
  map_smul' c x := by
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_div_assoc]
    exact tsum_mul_left

theorem factorialFunctional_bound (x : O hm) {M R : ℝ} (h : ∀ n,‖formal hm x n‖ ≤ M * R^n) :
    ‖factorialFunctional hm x‖ ≤ M * ∑' n,R^n / (n.factorial : ℝ) := by
  have s := Real.summable_pow_div_factorial R
  have t := (summable_factorial hm x).norm
  exact (norm_tsum_le_tsum_norm t).trans
    ((t.tsum_le_tsum (majorize _ h) (s.mul_left M)).trans_eq tsum_mul_left)

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
