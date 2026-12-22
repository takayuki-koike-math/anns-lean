module

public import ANNS.ChapterIII.SamuelSheafCanonical

/-! # ANNS III.2.71–72. A finite set of positive marks for the jet minors -/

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

/-- Only weights which are strictly positive are retained. -/
abbrev Tests (H : ℕ → ℕ) (k C : ℕ) :=
  Σ m : Fin (C+1), Fin (required H k m.val)

def mark (i : Tests H k C) := required H k i.1.val - i.2.val

theorem mark_pos (i : Tests H k C) : 0 < mark i := Nat.sub_pos_of_lt i.2.isLt

theorem Threshold.all (h : Threshold w I H k f ε L) (m r : ℕ) :
    Ideal.map f (minorIdeal α I k m r) ≤
      (Ideal.span {ε} * L)^(required H k m - r) := by
  rw [w.intrinsic,Ideal.map_le_iff_le_comap]
  refine Axes.minors_le_of_matrix.mpr fun q z hq hz l => ?_
  rw [Ideal.mem_comap]
  have e := Threshold.minor h q z hq hz
  rw [Clears,Fintype.card_fin] at e
  exact Ideal.pow_le_pow_right (Nat.sub_le_sub_left l _) e

def Checks (α : ℂ →+* A) (I : Ideal A) (H : ℕ → ℕ) (k C : ℕ)
    (f : A →+* B) (ε : B) (L : Ideal B) :=
  ∀ i : Tests H k C,
    Ideal.map f (minorIdeal α I k i.1.val i.2.val) ≤ (Ideal.span {ε} * L)^(mark i)

theorem Threshold.checks (h : Threshold w I H k f ε L) (C : ℕ) :
    Checks α I H k C f ε L :=
  fun i => Threshold.all h i.1.val i.2.val

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
