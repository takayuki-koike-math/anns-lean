module

public import ANNSUedaBridge.AdicNilpotent
public import ANNSUedaBridge.AdicGermCompletion

/-! # ANNS IV.2.22–24. The length of any axis jet is a ring invariant -/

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

theorem axis_prime : axis.IsPrime := by
  rw [axis,← PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

theorem variable_nilpotent (m : ℕ) : IsNilpotent (take axis m X) := by
  apply (nilpotent_power axis axis_prime _ _).mpr
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _

theorem variable_survives {n m : ℕ} (h : n < m) :
    take axis m X ^ (n+1) ≠ 0 := by
  rw [← map_pow,Ne,Ideal.Quotient.eq_zero_iff_mem,axis,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,X_pow_dvd_iff]
  intro t
  have eq := t (n+1) (Nat.succ_lt_succ h)
  simp at eq

theorem distinguish {n m : ℕ} (h : n < m) :
    ¬ Nonempty (Jet axis m ≃+* Jet axis n) :=
  no_equiv axis axis_prime _ (variable_nilpotent m) (variable_survives h)

theorem iso_iff (n m : ℕ) :
    Nonempty (Jet axis n ≃+* Jet axis m) ↔ n = m := by
  constructor
  · rintro ⟨e⟩
    rcases lt_trichotomy n m with h|h|h
    · exact False.elim (distinguish h ⟨e.symm⟩)
    · exact h
    · exact False.elim (distinguish h ⟨e⟩)
  rintro rfl
  exact ⟨RingEquiv.refl _⟩

theorem finite_iso_iff (c d : ℂ) (k l n m : ℕ) :
    Nonempty (Jet (marked c k) n ≃+* Jet (marked d l) m) ↔
      (k+1) * (n+1) = (l+1) * (m+1) := by
  rw [← index_succ,← index_succ,Nat.succ_inj,← iso_iff]
  exact ⟨fun ⟨e⟩ => ⟨((finite c k n).symm.trans e).trans (finite d l m)⟩,
    fun ⟨e⟩ => ⟨((finite c k n).trans e).trans (finite d l m).symm⟩⟩

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
