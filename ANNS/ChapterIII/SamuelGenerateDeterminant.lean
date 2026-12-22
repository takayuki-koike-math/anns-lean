module

public import ANNS.ChapterIII.SamuelGenerateColumns

/-! # ANNS III.2.71–72. Reducing determinants of arbitrary sections to a fixed finite family -/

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
variable {τ : Type} {z₀ : Cut ι k → A}

namespace Axes

variable [Fintype σ] [DecidableEq σ] [Fintype τ] {y₀ : τ → A}

theorem expand_det (v : τ → A) (c : σ → τ → A)
    (e : ∀ i j, w.op (p i) (z j) = ∑ l, c j l * w.op (p i) (v l)) :
    (w.table p z).det = ∑ q : σ → τ, (∏ j, c j (q j)) * (w.table p (v ∘ q)).det := by
  have t : w.table p z = Matrix.of fun i j => ∑ l, c j l * w.op (p i) (v l) :=
    Matrix.ext e
  rw [t,sum_columns (fun j l i => c j l * w.op (p i) (v l))]
  exact Finset.sum_congr rfl fun q _ => Matrix.det_mul_row _ _

theorem generate_det (h : IsUnit (w.table Subtype.val z₀).det) (hv : I = Ideal.span (range y₀))
    (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I)
    (ht : ∀ q : σ → τ × Cut ι k, (w.table p (products z₀ y₀ ∘ q)).det ∈ D) :
    (w.table p z).det ∈ D := by
  choose c e using fun j => w.generate_entries h hv (hz j)
  rw [expand_det (products z₀ y₀) c (fun i j => e j _ (hp i))]
  exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (ht q)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
