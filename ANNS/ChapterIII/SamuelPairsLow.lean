module

public import ANNS.ChapterIII.SamuelPairsCompose

/-! # ANNS III.2.71–72. Elimination of two columns agreeing in their first index -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1210000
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

theorem remainder_reduction (a : remainder p G g ∈
    approx (maximalIdeal B) (maximalIdeal B • pool G))
    (e : ∀ r, key o r ≤ key o s → g r ∈ maximalIdeal B) : g ∈ reductions o p G s := by
  have q : ∑ i, g (p i) • G i ∈ reductions o p G s := by
    apply Submodule.sum_mem
    intro i _
    apply le_approx
    rcases le_or_gt (key o (p i)) (key o s) with b|b
    · exact Submodule.mem_sup_right (Submodule.smul_mem_smul (e _ b) (pool_column G i))
    have t : G i ∈ later o p G s := by
      simpa only [push_zero] using later_mem G (l := i) (t := 0) (p := p)
        (o := o) (s := s) (by rw [add_zero]; exact b)
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ t)
  exact (Submodule.sub_mem_iff_left _ q).mp (reductions_mem a)

theorem reduce_common (a : remainder p G g₁ ∈
    approx (maximalIdeal B) (maximalIdeal B • pool G))
    (b : remainder p G g₂ ∈ approx (maximalIdeal B) (maximalIdeal B • pool G))
    (v : HeadAt o s g₁) (w : HeadAt o s g₂) :
    ReducesTo o p G s g₁ g₂ := by
  obtain ⟨c,h⟩ := (w.unit.dvd : g₂ s ∣ g₁ s)
  refine ⟨c,remainder_reduction ?_ ?_⟩
  · rw [map_sub,map_smul]
    exact Submodule.sub_mem _ a (Submodule.smul_mem _ _ b)
  intro r hr
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rcases hr.eq_or_lt with t|t
  · rw [key_inj o t,h,mul_comm,sub_self]
    exact Ideal.zero_mem _
  exact Ideal.sub_mem _ (v.earlier _ t) (Ideal.mul_mem_left _ _ (w.earlier _ t))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
