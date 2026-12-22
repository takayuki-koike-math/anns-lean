module

public import ANNS.ChapterIII.SamuelExpandWeight

/-! # ANNS III.2.71–72. Weighted determinants before and after row scaling -/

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

/-- Determinantal bound after scaling every row, before cancelling. -/
def raised (ε : B) (L : Ideal B) (n r : ℕ) := Ideal.span {ε^n} * L^(n-r)

theorem clears_iff_raised (a₁ : ε ∈ B⁰) :
    Clears ε L n r b ↔ ε^r * b ∈ raised ε L n r := by
  rw [raised,Ideal.mem_span_singleton_mul]
  exact ⟨Clears.divide,fun ⟨_,hc,e⟩ => Clears.of_divide a₁ hc e⟩

theorem term_bound (h : ∀ i, Weight L (ν i) (G i)) (p : σ → Multiset ι)
    (l : n ≤ ∑ i, ν i) (c : σ → B) (ε : B) :
    (array p (fun i => (ε^(ν i) * c i) • G i)).det ∈ raised ε L n (grade p) := by
  change (Matrix.of fun i j => (ε^(ν j) * c j) * array p G i j).det ∈ _
  rw [Matrix.det_mul_row _ (array p G),Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  refine Ideal.mul_mem_mul ?_ (weight_det h p l)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow ε l))

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]

theorem scaled_det (w : Axes α ι) (f : A →+* B) (ε : B)
    (p : σ → Multiset ι) (z : σ → A) :
    (array p fun j => scaled w f ε (z j)).det = ε^(grade p) * f (w.table p z).det := by
  rw [RingHom.map_det,grade,← Finset.prod_pow_eq_pow_sum,← Matrix.det_mul_column]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
