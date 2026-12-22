module

public import ANNS.ChapterIII.SamuelThresholdAway

/-! # ANNS III.2.71–72. Using arbitrary matrix index types and adjusting the degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 535000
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

theorem Threshold.minor [Fintype σ] [dec : DecidableEq σ]
    (a₀ : Threshold w I H k f ε L) (p : σ → Multiset ι) (z : σ → A)
    (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I) :
    Clears ε L (required H k (Fintype.card σ)) (grade p) (f (w.table p z).det) := by
  have e : dec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [e]
  exact a₀ p z hp hz

omit [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] in
theorem Clears.unit (h : Clears ε L n r (b*c)) (u₀ : IsUnit c) :
    Clears ε L n r b :=
  SurfaceDescent.cancel_unit u₀ h

omit [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] in
theorem Clears.adjust {q l : ℕ} (h : Clears ε L n r b) (e : n+l = r+q) :
    Clears ε L q l b := by
  unfold Clears at *
  rwa [show q-l = n-r by omega]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
