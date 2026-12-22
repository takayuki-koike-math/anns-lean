module

public import ANNS.ChapterIII.SamuelChangeDet

/-! # ANNS III.2.71–72. Coordinate independence of every filtered minor ideal -/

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

theorem minors_le_of_matrix :
    w.minors I k m r ≤ D ↔
      ∀ (q : Fin m → Multiset ι) (z : Fin m → A),
        (∀ i, (q i).card ≤ k) → (∀ j, z j ∈ I) → grade q ≤ r → (w.table q z).det ∈ D := by
  constructor
  · intro h q z hq hz l
    exact minors_le.mp h ⟨fun i => ⟨q i,hq i⟩,l⟩ z hz
  intro h
  exact minors_le.mpr fun p z hz => h _ _ (fun i => (p.val i).property) hz p.property

theorem minors_sub (w : Axes α ι) (w₁ : Axes α κ) (I : Ideal A) (k m r : ℕ) :
    w₁.minors I k m r ≤ w.minors I k m r := by
  apply minors_le_of_matrix.mpr
  intro q z hq hz l
  refine rows_det w w₁ q z fun p e => ?_
  exact minors_le_of_matrix.mp le_rfl p z (fun i => (e i).trans (hq i)) hz
    ((Finset.sum_le_sum fun i _ => e i).trans l)

theorem minors_eq (w : Axes α ι) (w₁ : Axes α κ) (I : Ideal A) (k m r : ℕ) :
    w₁.minors I k m r = w.minors I k m r :=
  le_antisymm (w.minors_sub w₁ _ _ _ _) (w₁.minors_sub w _ _ _ _)

end Axes

def minorIdeal (α : ℂ →+* A) (I : Ideal A) (k m r : ℕ) : Ideal A :=
  sSup {D | ∃ (ι : Type) (_inst : Fintype ι) (w : Axes α ι), w.minors I k m r = D}

theorem Axes.intrinsic (w : Axes α ι) (I : Ideal A) (k m r : ℕ) :
    minorIdeal α I k m r = w.minors I k m r := by
  refine le_antisymm (sSup_le ?_) (le_sSup (s := {D | ∃ (ι : Type) (_inst : Fintype ι)
    (u : Axes α ι), u.minors I k m r = D}) ⟨ι,inferInstance,w,rfl⟩)
  rintro _ ⟨κ,h,w₁,rfl⟩
  exact w.minors_sub w₁ I k m r

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
