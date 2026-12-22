module

public import ANNS.ChapterIII.SurfaceJacobianDirection

/-! # ANNS III.2.71–72. Differentiation lowers the order by at most one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

theorem FieldDer.estimate (d : FieldDer α) {Q : Ideal A} (h : a ∈ Q ^ (n+1)) :
    d a ∈ Q ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on (I := Q) (N := Q ^ (n + 1))
      (p := fun z => d z ∈ Q ^ (n + 1)) h ?_ ?_
    · intro u hu v hv
      change d (u * v) ∈ _
      rw [d.mul]
      apply Ideal.add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hu (ih hv)
      exact Ideal.mul_mem_right _ _ hv
    intro u v hu hv
    rw [d.add]
    exact Ideal.add_mem _ hu hv

theorem jac_estimate {Q : Ideal A} (α : ℂ →+* A) (h : a ∈ Q ^ (n+1)) :
    jac α a ≤ Q ^ n :=
  jac_le (Ideal.pow_le_pow_right (Nat.le_succ _) h) (fun d => d.estimate h)

theorem cast_unit (α : ℂ →+* A) (n : ℕ) : IsUnit ((n+1 : ℕ) : A) := by
  have hu : IsUnit ((n+1 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simpa only [map_natCast] using hu.map α

/-- The initial equation has a nonzero term of degree n, in the
maximal-ideal filtration. -/
structure Exact [IsLocalRing A] (a : A) (n : ℕ) : Prop where
  mem : a ∈ maximalIdeal A ^ n
  next : a ∉ maximalIdeal A ^ (n+1)

theorem Exact.of_order [IsLocalRing A] (h : HasOrder (Ideal.span {a}) n) : Exact a n :=
  ⟨(Ideal.span_singleton_le_iff_mem _).mp h.bound,
    fun he => h.sharp ((Ideal.span_singleton_le_iff_mem _).mpr he)⟩

theorem exact_order [IsLocalRing A] [IsNoetherianRing A] (hn : a ≠ 0)
    (hm : a ∈ maximalIdeal A) : ∃ n, Exact a (n+1) := by
  obtain ⟨n,h⟩ := has_order (mt Ideal.span_singleton_eq_bot.mp hn)
  have hp := h.pos (Ideal.span_singleton_ne_top hm)
  cases n with
  | zero => omega
  | succ n => exact ⟨n,Exact.of_order h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
