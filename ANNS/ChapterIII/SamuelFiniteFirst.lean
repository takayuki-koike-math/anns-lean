module

public import ANNS.ChapterIII.SamuelFiniteIff

/-! # ANNS III.2.71–72. The equation ideal is controlled whenever one target rank vanishes -/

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
variable {C : ℕ}

theorem required_pos (h : d ≤ k) (e : H d = 0) : 0 < required H k 1 := by
  have l : 1 - H d ≤ required H k 1 := Finset.single_le_sum
    (f := fun i => 1-H i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  exact lt_of_lt_of_le (by simp [e]) l

theorem Threshold.singles (h : Threshold w I H k f ε L) :
    Ideal.map f I ≤ (Ideal.span {ε} * L)^(required H k 1) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have e := Threshold.minor h (fun _ : Unit => 0) (fun _ => a)
    (fun _ => by simp) (fun _ => ha)
  simpa [Clears,grade,Axes.table,Matrix.det_unique] using e

theorem Threshold.first (a₀ : Threshold w I H k f ε L)
    (h : d ≤ k) (e : H d = 0) :
    Ideal.map f I ≤ Ideal.span {ε} * L :=
  (Threshold.singles a₀).trans (Ideal.pow_le_self (required_pos h e).ne')

theorem Checks.first (w : Axes α ι)
    (b₀ : Fintype.card (Cut ι k) ≤ C) (a₀ : Checks α I H k C f ε L)
    (h : d ≤ k) (e : H d = 0) :
    Ideal.map f I ≤ Ideal.span {ε} * L :=
  Threshold.first (Checks.threshold w b₀ a₀) h e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
