module

public import ANNSUedaBridge.AdicFactorialUnit

/-! # ANNS IV.2.22–24. Every finite section of every formal unit has a unit lift -/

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

open scoped Classical
namespace AnalyticLine
open FormalPrinciple.Change.Tower ANNS.HolomorphicGerm PowerSeries

theorem constant_of_finite {s t : Series} {n : ℕ} (e : take axis n s = take axis n t) :
    constantCoeff s = constantCoeff t := by
  have b : s - t ∈ axis := (Ideal.pow_le_self (by omega : n + 1 ≠ 0)) (Ideal.Quotient.eq.mp e)
  rw [axis,Ideal.mem_span_singleton,X_dvd_iff,map_sub] at b
  exact sub_eq_zero.mp b

theorem unit_of_match {c : ℂ} {k n : ℕ} (s : Limit (marked c k)) (u : IsUnit s)
    (a : O c) (e : take (marked c k) n a = level _ n s) : IsUnit a := by
  have t : take axis (index k n) (taylor c a) =
      take axis (index k n) (completed c k s) := by
    rw [← finite_of c k n a,e,completed_level]
  have h := u.map (completed c k)
  rw [unit_iff_taylor,isUnit_iff_constantCoeff,constant_of_finite t]
  exact h.map constantCoeff

theorem lift_unit {c : ℂ} {k : ℕ} (s : Limit (marked c k))
    (u : IsUnit s) (n : ℕ) :
    ∃ a : (O c)ˣ, take (marked c k) n a.val = level _ n s := by
  obtain ⟨a,e⟩ := Ideal.Quotient.mk_surjective (level _ n s)
  exact ⟨(unit_of_match s u a e).unit,e⟩

theorem example_2_22 (c : ℂ) (k : ℕ) :
    ∃ s : (Limit (marked c k))ˣ, (∀ n, ∃ a : (O c)ˣ,
      take (marked c k) n a.val = level _ n s.val) ∧
      s.val ∉ (of (marked c k)).range :=
  ⟨(factorial_unit c k).unit,lift_unit _ (factorial_unit c k),
    factorial_not_representable c k⟩

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
