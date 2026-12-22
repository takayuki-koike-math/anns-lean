module

public import ANNS.ChapterIII.SamuelThresholdClear

/-! # ANNS III.2.71–72. The weighted minor conditions at one stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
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

def grade [Fintype σ] (p : σ → Multiset ι) := ∑ j, (p j).card

/-- Conditions at a stalk in terms of minors of jets of sections of I.
The cases L = ⊤ and L = the maximal ideal describe integrality and
persistence of the prescribed orders, respectively. -/
def Threshold (w : Axes α ι) (I : Ideal A) (H : ℕ → ℕ) (k : ℕ) (f : A →+* B)
    (ε : B) (L : Ideal B) : Prop :=
  ∀ {σ : Type} [Fintype σ] (p : σ → Multiset ι) (z : σ → A),
    (∀ i, (p i).card ≤ k) → (∀ j, z j ∈ I) →
    Clears ε L (required H k (Fintype.card σ)) (grade p) (f (w.table p z).det)

namespace Threshold

variable (a₀ : Threshold w I H k f ε L)
include a₀

theorem weaken {L₁ : Ideal B} (l : L ≤ L₁) : Threshold w I H k f ε L₁ :=
  fun p z hp hz => (a₀ p z hp hz).weak l

theorem replace (h : ∀ i, i ≤ k → H i = H₁ i) : Threshold w I H₁ k f ε L := by
  intro σ _ p z hp hz
  rw [← required_agree h]
  exact a₀ p z hp hz

theorem unit_bound [IsLocalRing B] [Fintype σ]
    (u : ε ∈ maximalIdeal B ∨ L ≤ maximalIdeal B)
    (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I) (q : IsUnit (w.table p z).det) :
    required H k (Fintype.card σ) ≤ grade p :=
  le_of_not_gt fun l => (a₀ p z hp hz).obstruction l u (q.map f)

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
