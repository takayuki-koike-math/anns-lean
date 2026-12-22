module

public import ANNS.ChapterIII.SamuelGenerateFull

/-! # ANNS III.2.71–72. Relations among columns survive simultaneous multiplication -/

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

theorem product_step (w : Axes α ι) (s : Multiset ι) (i : ι) (x y : A) :
    w.op (i ::ₘ s) (x*y) = w.op s (x * w.dir i y) + w.op s (w.dir i x * y) := by
  rw [w.last,← w.add,FieldDer.mul]
  congr 1
  ring

/-- The same coefficients work after multiplication, since the relation
holds for every derivative of order at most the cutoff. -/
theorem transfer [Fintype σ] (c : σ → A) (s : Multiset ι)
    (e : ∀ t : Multiset ι, t.card ≤ s.card →
      w.op t x = ∑ j, c j * w.op t (z j)) (y : A) :
    w.op s (x*y) = ∑ j, c j * w.op s (z j*y) := by
  induction s using Multiset.induction_on generalizing x z y with
  | empty =>
    have f := e 0 le_rfl
    simp only [empty] at f ⊢
    rw [f,Finset.sum_mul]
    simp [mul_assoc]
  | cons i s ih =>
    have t (u : Multiset ι) (l : u.card ≤ s.card) :
        w.op u (w.dir i x) = ∑ j, c j * w.op u (w.dir i (z j)) := by
      simpa only [w.last] using e (i ::ₘ u) (by simpa)
    have t₁ := ih (fun u l => e u (l.trans (by simp))) (w.dir i y)
    have t₂ := ih (z := fun j => w.dir i (z j)) t y
    simp only [w.product_step,mul_add,Finset.sum_add_distrib,t₁,t₂]

theorem multiply (h : IsUnit (w.table Subtype.val z₀).det) (x y : A) :
    ∃ c : Cut ι k → A, w.column k (x*y) = ∑ j, c j • w.column k (z₀ j*y) := by
  obtain ⟨c,e⟩ := w.coefficients h x
  refine ⟨c,?_⟩
  funext s
  rw [Finset.sum_apply]
  exact w.transfer (z := z₀) c s.val (fun u l => e u (l.trans s.property)) y

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
