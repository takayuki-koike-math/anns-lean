module

public import ANNS.ChapterIII.SamuelCramerBorder

/-! # ANNS III.2.71–72. Weight on every normalized pivot coefficient -/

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

variable [Fintype σ] [DecidableEq σ]

/-- A pivot square with the prescribed cumulative ranks. -/
structure Square (w : Axes α ι) (I : Ideal A) (H : ℕ → ℕ) (k : ℕ)
    (p : σ → Multiset ι) (z : σ → A) : Prop where
  within : ∀ i, (p i).card ≤ k
  inside : ∀ i, z i ∈ I
  unit : IsUnit (w.table p z).det
  levels : ∀ i, i ≤ k → below (fun j => (p j).card) i = H i

namespace Square

variable (a₀ : Square w I H k p z)
include a₀

theorem cost : required H k (Fintype.card σ) = grade p :=
  required_eq (fun i => (p i).card) a₀.levels fun i => (a₀.within i).trans (Nat.le_succ k)

theorem cost_more : required H k (Fintype.card (σ ⊕ Unit)) = grade p + (k+1) := by
  have l : ∀ i, i ≤ k → H i ≤ Fintype.card σ := by
    intro i hi
    rw [← a₀.levels i hi]
    exact Fintype.card_subtype_le _
  rw [Fintype.card_sum,Fintype.card_unit,required_add _ _ l,a₀.cost,mul_one]

theorem entry_bound (a₁ : Threshold w I H k f ε L) (j : σ) (s : Multiset ι) :
    Clears ε L (p j).card s.card (f (w.normalized p z j s)) := by
  by_cases h : s.card ≤ k
  · have t₀ : ∀ i, (Function.update p j s i).card ≤ k := by
      intro i
      by_cases t : i = j
      · simpa [t] using h
      simpa [t] using a₀.within i
    have m₀ := Threshold.minor a₁ _ z t₀ a₀.inside
    rw [a₀.cost,w.det_change a₀.unit,map_mul] at m₀
    exact (m₀.unit (a₀.unit.map f)).adjust (grade_update p j s)
  exact Clears.low ((a₀.within j).trans (le_of_not_ge h))

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
