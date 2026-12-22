module

public import ANNSUedaBridge.AdicGermCompletion
public import ANNSUedaBridge.FormalFactorialRadius

/-! # ANNS IV.2.22–24. A compatible system of units which cannot be represented by a germ -/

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

open LinearTube.PowerGerm

theorem factorial_not_taylor (c : ℂ) : factorialSeries ∉ (taylor c).range := by
  intro h
  obtain ⟨r,hr,v⟩ := convergence_iff.mp ((taylor_range c).mp h)
  have z : (0 : ℝ) < r / 2 := half_pos hr
  have l : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos z]
    exact half_lt_self hr
  exact (Complex.ofReal_ne_zero.mpr z.ne') ((summable_factorial_iff _).mp (v _ l))

def formalFactorial (c : ℂ) (k : ℕ) : Limit (marked c k) :=
  (completed c k).symm factorialSeries

theorem factorial_unit (c : ℂ) (k : ℕ) : IsUnit (formalFactorial c k) :=
  isUnit_factorialSeries.map (completed c k).symm

theorem factorial_not_representable (c : ℂ) (k : ℕ) :
    formalFactorial c k ∉ (of (marked c k)).range := by
  rintro ⟨a,h⟩
  have e := congrArg (completed c k) h
  rw [completed_of,formalFactorial,RingEquiv.apply_symm_apply] at e
  exact factorial_not_taylor c ⟨a,e⟩

theorem finite_units (c : ℂ) (k n : ℕ) :
    IsUnit (level (marked c k) n (formalFactorial c k)) :=
  (factorial_unit c k).map (level _ n)

theorem formal_nonanalytic (c : ℂ) (k : ℕ) :
    ∃ s : Limit (marked c k), IsUnit s ∧
      (∀ n, ∃ a : O c, take (marked c k) n a = level _ n s) ∧
      ¬ ∃ a : O c, ∀ n, take (marked c k) n a = level _ n s := by
  refine ⟨formalFactorial c k,factorial_unit c k,
    fun n => Ideal.Quotient.mk_surjective _,?_⟩
  rintro ⟨a,h⟩
  exact factorial_not_representable c k ⟨a,FormalPrinciple.Change.Tower.ext h⟩

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
