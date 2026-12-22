module

public import ANNS.ChapterIII.SamuelExpandTerm

/-! # ANNS III.2.71–72. The order estimate for the entire matrix -/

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

theorem expansion_bound (h : ∀ i, Weight L (k+1) (G i))
    (e : ∀ j, Weight L (d₀ j) (U j))
    (u : ∀ i, i ≤ k → below d₀ i ≤ H i) (c : σ → τ → B)
    (ε : B) (p : σ → Multiset ι) :
    (array p (fun i => ε^(k+1) • G i + ∑ j, (ε^(d₀ j) * c i j) • U j)).det ∈
      raised ε L (required H k (Fintype.card σ)) (grade p) := by
  let g (i : σ) (q : Option τ) :=
    (ε^(q.elim (k+1) d₀) * q.elim 1 (c i)) • q.elim (G i) U
  have t : (fun i => ε^(k+1) • G i + ∑ j, (ε^(d₀ j) * c i j) • U j) =
      fun i => ∑ q, g i q := by
    funext i
    rw [Fintype.sum_option]
    simp [g]
  rw [t,array_sum]
  exact Ideal.sum_mem _ fun q _ => selection_bound h e u q
    (fun i => (q i).elim 1 (c i)) ε p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
