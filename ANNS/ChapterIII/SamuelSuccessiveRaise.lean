module

public import ANNS.ChapterIII.SamuelSuccessiveSweep

/-! # ANNS III.2.71–72. Repeated elimination with a finite reserve of rows -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable [IsLocalRing B] {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}
variable [Fintype σ]
namespace Prepared

variable (a₀ : Prepared o p G k)
include a₀

variable [Fintype ι]

/-- A quadratic reserve in the number of rows suffices. Only divisibility
of the entries by the requested ideal power is needed. -/
theorem raise_coefficients (h : g ∈ approx (maximalIdeal B) (pool G)) (n d : ℕ)
    (e : ∀ t : Multiset ι, t.card ≤ d+n*n → g t ∈ maximalIdeal B ^ n) :
    g ∈ maximalIdeal B ^ n • pool G ⊔ errorSpace (maximalIdeal B) d := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero,Submodule.one_smul]
    exact approx_le _ _ d h
  | succ n ih =>
    have q : d+(n+1)+n*n ≤ d+(n+1)*(n+1) := by
      rw [Nat.add_mul n 1,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    have r := ih (d+(n+1)) fun t ht =>
      Ideal.pow_le_pow_right (Nat.le_succ n) (e t (ht.trans q))
    obtain ⟨y,a,b⟩ := near_iff.mp r
    have u : ∀ t : Multiset ι, t.card ≤ d → y t ∈ maximalIdeal B ^ (n+1) := by
      intro t ht
      have v : g t - y t ∈ maximalIdeal B ^ (n+1) :=
        Ideal.pow_le_pow_right (by omega : n+1 ≤ d+(n+1)-t.card) (b t)
      exact (Submodule.sub_mem_iff_right _ (e t (by omega))).mp v
    have t := a₀.sweep (le_approx _ _ a) u
    exact (Submodule.sub_mem_iff_left _ t).mp
      (Submodule.mem_sup_right (b.mono (Nat.le_add_right _ _)))

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
