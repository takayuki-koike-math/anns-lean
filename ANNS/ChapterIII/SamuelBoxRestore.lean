module

public import ANNS.ChapterIII.SamuelBoxLex

/-! # ANNS III.2.71–72. Recovering the marked orders of the normalized columns -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}

variable [IsLocalRing B] [IsNoetherianRing B] [Fintype ι]
variable (W : Axes β ι)
variable {N : Set (Multiset ι)}

include W

theorem Columns.order (a : Columns w J N k) (d : ∀ i, i ≤ k → profile β J i ≤ counts N i)
    (u : g ∈ w.space J) (r : n ≤ k+1)
    (t : ∀ s ∈ N, s.card < n → g s = 0) : Weight (maximalIdeal B) n g := by
  cases n with
  | zero => exact Weight.of_low (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ n =>
    have l := Nat.le_of_succ_le_succ r
    exact (a.truncate l).restore W (fun i hi => d i (hi.trans l)) u
      fun s => t _ s.property (Nat.lt_succ_of_le s.val.property)

theorem Columns.column_weight (a : Columns w J N k)
    (d : ∀ i, i ≤ k → profile β J i ≤ counts N i)
    (u : g ∈ w.space J) (p : Positions N k)
    (t : ∀ s : Positions N k, g s.val.val = if s = p then 1 else 0) :
    Weight (maximalIdeal B) p.val.val.card g := by
  refine a.order W d u (p.val.property.trans (Nat.le_succ k)) ?_
  intro s h l
  let v : Positions N k := ⟨⟨s,l.le.trans p.val.property⟩,h⟩
  have e : v ≠ p := fun q => l.ne (congrArg (fun i : Positions N k => i.val.val.card) q)
  exact (t v).trans (ite_eq_right e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
