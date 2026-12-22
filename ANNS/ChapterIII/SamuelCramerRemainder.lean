module

public import ANNS.ChapterIII.SamuelCramerSquare

/-! # ANNS III.2.71–72. The extra degree on every residual coefficient and existence of the square -/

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

theorem Square.remainder_bound (a₀ : Square w I H k p z) (a₁ : Threshold w I H k f ε L)
    (ha : a ∈ I) (s : Multiset ι) :
    Clears ε L (k+1) s.card (f (w.residueColumn p z a s)) := by
  by_cases h : s.card ≤ k
  · have t₀ : ∀ i, (appendOne p s i).card ≤ k := by
      rintro (i | _)
      · exact a₀.within i
      exact h
    have t₁ : ∀ i, appendOne z a i ∈ I := by
      rintro (i | _)
      · exact a₀.inside i
      exact ha
    have m₀ := Threshold.minor a₁ _ _ t₀ t₁
    rw [a₀.cost_more,grade_append,w.det_append a₀.unit,map_mul] at m₀
    exact (m₀.unit (a₀.unit.map f)).adjust (by omega)
  exact Clears.low (Nat.lt_of_not_ge h)

namespace Axes

theorem table_unit (p : σ → Multiset ι) (z : σ → A)
    (h : ∀ i j, w.entry (p i) (z j) = if i = j then 1 else 0) :
    IsUnit (w.table p z).det := by
  rename_i dec
  have e : dec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [e] at h ⊢
  exact w.pivot_unit p z h

theorem square (w : Axes α ι) (o : MonomialOrder ι)
    (e : ∀ i, i ≤ k → H i = profile α I i) :
    ∃ z : Positions (w.diagram o I) k → A,
      Square w I H k slot z ∧
        ∀ i j, w.entry (slot i) (z j) = if i = j then 1 else 0 := by
  obtain ⟨z,h,t⟩ := w.pivots o I k
  refine ⟨z,⟨fun i => i.val.property,h,w.table_unit slot z (fun i j => t j i),?_⟩,
    fun i j => t j i⟩
  intro i hi
  rw [e i hi,w.profile_eq o,slot_below _ hi]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
