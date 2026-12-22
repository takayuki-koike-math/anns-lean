module

public import ANNS.ChapterIII.SamuelSuccessiveRaise

/-! # ANNS III.2.71–72. Extra vanishing in the constant row -/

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

theorem constant_mem (b : ∀ i, d ≤ (p i).card) (h : g ∈ pool G) :
    g 0 ∈ maximalIdeal B ^ d := by
  refine eval_span (C := fun _ _ => True) (fun i t _ => ?_) h
  exact ((a₀.weight i t).mono (by rw [Multiset.card_add]; exact (b i).trans (Nat.le_add_right _ _))).constant

variable [Fintype ι]

/-- Entrywise divisibility through a finite degree forces extra divisibility
of the constant row by the minimum generator order. -/
theorem gain (b : ∀ i, d ≤ (p i).card) (h : g ∈ approx (maximalIdeal B) (pool G))
    (n : ℕ) (e : ∀ t : Multiset ι, t.card ≤ n+d+n*n → g t ∈ maximalIdeal B ^ n) :
    g 0 ∈ maximalIdeal B ^ (n+d) := by
  obtain ⟨y,u,v⟩ := near_iff.mp (a₀.raise_coefficients h n (n+d) e)
  have c := eval_power (fun _ t => a₀.constant_mem b t) u
  exact (Submodule.sub_mem_iff_left _ c).mp v.constant

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
