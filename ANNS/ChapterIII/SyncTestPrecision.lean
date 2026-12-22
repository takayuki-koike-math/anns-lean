module

public import ANNS.ChapterIII.SyncTestClosure

/-! # ANNS III.2.71–72. Approximate columns in each Artinian quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open Samuel Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D I : Ideal A}
    {a x y : A} {ι σ τ : Type} {m n k d r C₀ : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {H : ℕ → ℕ}
variable {p : σ → Multiset ι} {z : σ → A}

variable [IsLocalRing A] [Fintype τ]

def precision (D : Ideal A) (n : ℕ) := D ⊔ maximalIdeal A ^ n

theorem column_mod (X : τ → Multiset ι → A) (g : Multiset ι → A)
    (e : g ∈ approx (maximalIdeal A) (Submodule.span A (range X) ⊔ jetKernel D d))
    (n : ℕ) :
    ∃ c : τ → A, ∀ s : Multiset ι, s.card ≤ d →
      Ideal.Quotient.mk (precision D n) (g s) =
        ∑ l, Ideal.Quotient.mk (precision D n) (c l) *
          Ideal.Quotient.mk (precision D n) (X l s) := by
  obtain ⟨y,hy,q⟩ := approx_get e (n+d)
  obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hz
  refine ⟨c,fun s l => ?_⟩
  have h : (g - ((∑ i, c i • X i) + t)) s ∈ maximalIdeal A ^ n :=
    Ideal.pow_le_pow_right (by omega : n ≤ n+d-s.card) (q s)
  have b : t s ∈ D := ht s l
  rw [Pi.sub_apply,Pi.add_apply,Finset.sum_apply] at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  simp only [← map_mul,← map_sum]
  apply Ideal.Quotient.eq.mpr
  rw [← sub_add_cancel (g s - ∑ i, c i * X i s) (t s),sub_sub]
  exact (precision D n).add_mem (Submodule.mem_sup_right h) (Submodule.mem_sup_left b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
