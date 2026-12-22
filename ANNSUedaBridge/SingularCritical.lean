module

public import ANNSUedaBridge.SingularFamily

/-! # ANNS III.3.11. The complex critical point rules out identically periodic iterates. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

def entire (t : ℝ) (z : ℂ) := z+t + Complex.sin (2*(Real.pi:ℂ)*z) / (4*(Real.pi:ℂ))

theorem entire_reg (t : ℝ) (z : ℂ) : AnalyticAt ℂ (entire t) z := by
  have h := (Complex.analyticAt_sin (x := 2*(Real.pi:ℂ)*z)).comp
    (f := fun v => 2*(Real.pi:ℂ)*v) (analyticAt_const.mul analyticAt_id)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (analyticAt_id.add analyticAt_const).add (h.div (analyticAt_const (v := 4*(Real.pi:ℂ))) (mul_ne_zero (by norm_num) hp))

theorem critical (t : ℝ) : ∃ z : ℂ, HasDerivAt (entire t) 0 z := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨w,hw⟩ := Complex.cos_surjective (-2)
  let z := w/(2*(Real.pi:ℂ))
  have h := ((hasDerivAt_id' z).add_const (t:ℂ)).add
    (((Complex.hasDerivAt_sin _).comp z ((hasDerivAt_id' z).const_mul (2*(Real.pi:ℂ)))).div_const
      (4*(Real.pi:ℂ)))
  refine ⟨z,?_⟩
  convert h using 1
  · rfl
  rw [show 2*(Real.pi:ℂ)*z = w by unfold z;field_simp,hw]
  field_simp
  ring

theorem entire_iterate (t : ℝ) (q : ℕ) (z : ℂ) : AnalyticAt ℂ (entire t)^[q] z := by
  induction q with
  | zero => exact analyticAt_id
  | succ q ih =>
    rw [iterate_succ']
    exact (entire_reg _ _).comp ih

theorem not_translation (t : ℝ) (p : ℤ) (hq : 0 < q) :
    ¬ EqOn (entire t)^[q] (fun z : ℂ => z+p) univ := by
  intro h
  obtain ⟨z,hz⟩ := critical t
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have k := ((entire_iterate t q (entire t z)).differentiableAt.hasDerivAt.comp z hz)
  rw [← iterate_succ, mul_zero,show (entire t)^[q.succ] = fun z : ℂ => z+p from funext fun x => h (mem_univ x)] at k
  exact zero_ne_one (k.unique ((hasDerivAt_id' z).add_const (p:ℂ)))

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
