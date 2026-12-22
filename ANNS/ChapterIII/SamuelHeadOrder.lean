module

public import ANNS.ChapterIII.SamuelHeadProduct

/-! # ANNS III.2.71–72. Addition of leading indices and cancellation at a prescribed order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

namespace Axes

theorem leading_mul (p : w.Leading o s x) (q : w.Leading o t y) :
    w.Leading o (s+t) (x*y) := by
  obtain ⟨c,hc,r⟩ := w.gap_monomial q
  apply w.leading_of_gap (w.leading_scale (w.leading_times p t) hc)
  rw [mul_comm x,← mul_assoc,← sub_mul]
  exact w.gap_product p r

theorem has_leading (o : MonomialOrder ι) (e : x ≠ 0) : ∃ s, w.Leading o s x := by
  by_contra h
  apply e
  have t : x ∈ ⨅ n : ℕ, maximalIdeal A ^ n := by
    apply Ideal.mem_iInf.mpr
    intro k
    cases k with
    | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
    | succ k =>
      by_contra b
      obtain ⟨s,g⟩ := w.has_leader o b
      exact h ⟨s.val,g⟩
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top,
    Ideal.mem_bot] at t

theorem cancel_order (p : w.Leading o s x)
    (e : x*y ∈ maximalIdeal A ^ (s.card+n)) : y ∈ maximalIdeal A ^ n := by
  cases n with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n =>
    by_contra t
    obtain ⟨r,g⟩ := w.has_leader o t
    apply (w.leading_order o (w.leading_mul p g)).2
    refine Ideal.pow_le_pow_right ?_ e
    rw [Multiset.card_add]
    have := r.property
    omega

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
