module

public import ANNS.ChapterIII.SamuelGenerateDeterminant

/-! # ANNS III.2.71–72. The finite presentation of the ideal for a prescribed degree bound -/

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

/-- Admissible lists of rows, with total degree at most r. -/
abbrev Picks (ι : Type) (k m r : ℕ) :=
  {p : Fin m → Cut ι k // grade (fun i => (p i).val) ≤ r}

def indices (p : Picks ι k m r) (i : Fin m) := (p.val i).val

namespace Axes

def minors (w : Axes α ι) (I : Ideal A) (k m r : ℕ) : Ideal A :=
  Ideal.span {a | ∃ (p : Picks ι k m r) (z : Fin m → A),
    (∀ j, z j ∈ I) ∧ (w.table (indices p) z).det = a}

theorem minors_le :
    w.minors I k m r ≤ D ↔
      ∀ (p : Picks ι k m r) (z : Fin m → A),
        (∀ j, z j ∈ I) → (w.table (indices p) z).det ∈ D := by
  rw [minors,Ideal.span_le]
  exact ⟨fun h p z hz => h ⟨p,z,hz,rfl⟩,fun h a ⟨p,z,hz,t⟩ => t ▸ h p z hz⟩

theorem minors_span [Fintype σ] (h : IsUnit (w.table Subtype.val z₀).det)
    (hv : I = Ideal.span (range z)) (m r : ℕ) :
    w.minors I k m r = Ideal.span (range fun q : Picks ι k m r × (Fin m → σ × Cut ι k) =>
      (w.table (indices q.1) (products z₀ z ∘ q.2)).det) := by
  apply le_antisymm
  · refine minors_le.mpr fun p v hv₁ => ?_
    exact generate_det h hv (fun i => (p.val i).property) hv₁
      fun q => Ideal.subset_span (mem_range_self (p,q))
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨p,q⟩,rfl⟩
  exact minors_le.mp le_rfl p _ (fun j => products_mem hv z₀ (q j))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
