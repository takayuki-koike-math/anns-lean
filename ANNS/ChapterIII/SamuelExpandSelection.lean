module

public import ANNS.ChapterIII.SamuelExpandScaled

/-! # ANNS III.2.71–72. Distinct pivot indices in nonzero terms -/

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
    {q : σ → Option τ}

omit [Fintype τ] in
/-- A nonzero term of the expansion can use each pivot at most once. -/
theorem selected_once (h : (array p fun i => (q i).elim (G i) U).det ≠ 0)
    {i j : σ} {l : τ} (u : q i = some l) (v : q j = some l) : i = j := by
  by_contra e
  apply h
  apply Matrix.det_zero_of_column_eq e
  intro s
  simp [array,u,v]

theorem selected_count (h : (array p fun i => (q i).elim (G i) U).det ≠ 0)
    (d₀ : τ → ℕ) (l : d ≤ k) :
    below (fun i => (q i).elim (k+1) d₀) d ≤ below d₀ d := by
  have e (i : {i // (q i).elim (k+1) d₀ ≤ d}) :
      ∃ j : {j // d₀ j ≤ d}, q i.val = some j.val := by
    have a := i.property
    cases v : q i.val with
    | none => simp [v] at a; omega
    | some j => exact ⟨⟨j,by simpa [v] using a⟩,rfl⟩
  choose t ht using e
  exact Fintype.card_le_of_injective t fun i j r =>
    Subtype.ext (selected_once h (ht i) (by rw [ht j,r]))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
