module

public import ANNS.ChapterIII.SamuelGenerateSize

/-! # ANNS III.2.71–72. The order filtration on coordinate differential operators -/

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

namespace Axes

def operators (w : Axes α ι) (n : ℕ) : Submodule A (A → A) :=
  Submodule.span A (range fun t : Cut ι n => w.op t.val)

theorem operator (w : Axes α ι) (l : s.card ≤ n) : w.op s ∈ w.operators n :=
  Submodule.subset_span (mem_range_self (⟨s,l⟩ : Cut ι n))

theorem operators_mono (w : Axes α ι) : Monotone w.operators := by
  intro k n l
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact w.operator (i.property.trans l)

theorem differentiate_op (w : Axes α ι) (d₀ : FieldDer α) (l : s.card ≤ n) :
    (fun a => d₀ (w.op s a)) ∈ w.operators (n+1) := by
  have e : (fun a => d₀ (w.op s a)) =
      ∑ i, d₀ (w.coord i) • w.op (i ::ₘ s) := by
    funext a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,step]
    exact w.toFrame.expansion w.coeff d₀ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ => (w.operators (n+1)).smul_mem _
    (w.operator (by simpa using l))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
