module

public import ANNS.ChapterIII.SamuelRemainderWeight

/-! # ANNS III.2.71–72. Removing the exceptional power leaves a coefficient factor -/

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

open scoped Pointwise

theorem pow_factor (M : Submodule B (Multiset ι → B)) (l : d ≤ k) (h : ε ∈ J) :
    ε^(k+1) • M ≤ ε^d • (J • M) := by
  intro g a
  obtain ⟨y,t,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp a
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_assoc,pow_add,mul_smul]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨ε^(v+1) • y,Submodule.smul_mem_smul ?_ t,rfl⟩
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ h

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι] (W : Axes β ι)
include W

theorem remove_power (o : MonomialOrder ι) (e : ε ∈ B⁰) (u : ¬ IsUnit ε) (l : d ≤ k)
    (h : ε^d • g ∈ approx (maximalIdeal B) (ε^(k+1) • M)) :
    g ∈ approx (maximalIdeal B) (maximalIdeal B • M) := by
  have r : ε^d ≠ 0 := nonZeroDivisors.ne_zero (pow_mem e _)
  exact W.cancel_approx o r
    (approx_mono _ (pow_factor M l (show ε ∈ maximalIdeal B from u)) h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
