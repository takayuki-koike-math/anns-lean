module

public import ANNS.ChapterIII.SamuelChangeSpan

/-! # ANNS III.2.71–72. The row expansion respects every degree bound -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}
variable {κ : Type} [Fintype κ] {w₁ : Axes α κ}

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem sum_rows_dep [Fintype σ] [DecidableEq σ]
    {τ : σ → Type} [∀ i, Fintype (τ i)] (g : (i : σ) → τ i → σ → A) :
    (Matrix.of (fun i => ∑ j, g i j)).det =
      ∑ q : (i : σ) → τ i, (Matrix.of fun i => g i (q i)).det :=
  Matrix.detRowAlternating.toMultilinearMap.map_sum g

namespace Axes

variable [Fintype σ] [DecidableEq σ]

theorem rows_det (w : Axes α ι) (w₁ : Axes α κ)
    (q : σ → Multiset κ) (z : σ → A)
    (h : ∀ p : σ → Multiset ι, (∀ i, (p i).card ≤ (q i).card) → (w.table p z).det ∈ D) :
    (w₁.table q z).det ∈ D := by
  choose c e using fun i => w.change w₁ (q i)
  let g (i : σ) (t : Cut ι (q i).card) (j : σ) := c i t * w.op t.val (z j)
  have t : w₁.table q z = Matrix.of (fun i => ∑ l, g i l) := by
    ext i j
    rw [Matrix.of_apply,Finset.sum_apply]
    exact e i (z j)
  rw [t,sum_rows_dep g]
  apply Ideal.sum_mem
  intro r _
  let v (i : σ) := (r i).val
  change (Matrix.of (fun i j => c i (r i) * w.table v z i j)).det ∈ D
  rw [Matrix.det_mul_column _ (w.table v z)]
  exact Ideal.mul_mem_left _ _ (h v fun i => (r i).property)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
