module

public import ANNS.ChapterIII.SamuelFiniteTests

/-! # ANNS III.2.71–72. A cutoff by the number of available rows suffices -/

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

theorem Checks.threshold (w : Axes α ι)
    (b₀ : Fintype.card (Cut ι k) ≤ C) (h : Checks α I H k C f ε L) :
    Threshold w I H k f ε L := by
  intro σ _ p z hp hz
  by_cases t : (w.table p z).det = 0
  · rw [t,map_zero]
    exact Ideal.zero_mem _
  by_cases l : grade p < required H k (Fintype.card σ)
  · have q := (w.minor_size hp t).trans b₀
    let i : Tests H k C := ⟨⟨_,Nat.lt_succ_of_le q⟩,⟨_,l⟩⟩
    have a : (w.table p z).det ∈ minorIdeal α I k i.1.val i.2.val := by
      rw [w.intrinsic]
      exact w.minor_mem hp hz le_rfl
    exact h i (Ideal.mem_map_of_mem f a)
  exact Clears.low (le_of_not_gt l)

theorem checks_iff (w : Axes α ι) (b₀ : Fintype.card (Cut ι k) ≤ C) :
    Checks α I H k C f ε L ↔ Threshold w I H k f ε L :=
  ⟨Checks.threshold w b₀,fun h => Threshold.checks h C⟩

variable (w : Axes α ι)
include w in
theorem Checks.start (I : Ideal A) (H : ℕ → ℕ) (k C : ℕ) :
    Checks α I H k C (RingHom.id A) 1 ⊤ :=
  Threshold.checks (Threshold.start w I H k) C

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
