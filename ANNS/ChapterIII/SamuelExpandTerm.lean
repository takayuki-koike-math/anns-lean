module

public import ANNS.ChapterIII.SamuelExpandSelection

/-! # ANNS III.2.71–72. Bounds on each summand of the expansion -/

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

variable [Fintype τ] {d₀ : τ → ℕ} {U : τ → Multiset ι → B}

/-- A term with a repeated pivot vanishes. All other terms have
the degree forced by the cumulative pivot counts. -/
theorem selection_bound (h : ∀ i, Weight L (k+1) (G i))
    (e : ∀ j, Weight L (d₀ j) (U j))
    (u : ∀ i, i ≤ k → below d₀ i ≤ H i) (q : σ → Option τ)
    (c : σ → B) (ε : B) (p : σ → Multiset ι) :
    (array p (fun i =>
      (ε^((q i).elim (k+1) d₀) * c i) • (q i).elim (G i) U)).det ∈
        raised ε L (required H k (Fintype.card σ)) (grade p) := by
  by_cases t : (array p fun i => (q i).elim (G i) U).det = 0
  · have eq := Matrix.det_mul_row (fun i => ε^((q i).elim (k+1) d₀) * c i)
      (array p fun i => (q i).elim (G i) U)
    rw [t,mul_zero] at eq
    change (Matrix.of fun i j => (ε^((q j).elim (k+1) d₀) * c j) *
      array p (fun i => (q i).elim (G i) U) i j).det ∈ _
    rw [eq]
    exact Ideal.zero_mem _
  have l := required_le (fun i => (q i).elim (k+1) d₀)
    (fun i hi => (selected_count t d₀ hi).trans (u i hi))
  refine term_bound (G := fun i => (q i).elim (G i) U) ?_ p l c ε
  intro i
  cases q i with
  | none => exact h i
  | some j => exact e j

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
