module

public import ANNS.ChapterIII.SamuelExpandSum

/-! # ANNS III.2.71–72. Order of the determinant of weighted columns -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable {τ : Type} [Fintype σ] [DecidableEq σ] {p : σ → Multiset ι}
variable {G : σ → Multiset ι → B}

omit [DecidableEq σ] in
theorem total_weight (p : σ → Multiset ι) (ν : σ → ℕ) (q : Equiv.Perm σ) :
    (∑ i, ν i) - grade p ≤ ∑ i, (ν i - (p (q i)).card) := by
  have e : ∑ i, (p (q i)).card = grade p :=
    Equiv.sum_comp q fun i => (p i).card
  rw [Nat.sub_le_iff_le_add,← e,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by omega

omit [DecidableEq σ] in
theorem weight_product (h : ∀ i, Weight L (ν i) (G i))
    (p : σ → Multiset ι) (q : Equiv.Perm σ) :
    ∏ i, G i (p (q i)) ∈ L ^ ((∑ i, ν i) - grade p) := by
  apply Ideal.pow_le_pow_right (total_weight p ν q)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => h i _

theorem weight_det (h : ∀ i, Weight L (ν i) (G i)) (p : σ → Multiset ι)
    (l : n ≤ ∑ i, ν i) : (array p G).det ∈ L ^ (n - grade p) := by
  apply Ideal.pow_le_pow_right (Nat.sub_le_sub_right l _)
  rw [Matrix.det_apply']
  exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (weight_product h p q)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
