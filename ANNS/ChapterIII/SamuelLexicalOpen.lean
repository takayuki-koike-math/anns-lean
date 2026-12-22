module

public import ANNS.ChapterIII.SamuelLexicalInduction

/-! # ANNS III.2.71–72. Open rank comparisons from coordinatewise semicontinuity -/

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

open Filter Topology
variable [Fintype ι] {D G : Set (Multiset ι)} {N : ℕ → Set (Multiset ι)}
variable {H : ℕ → ℕ}
variable {P₁ P₂ P₃ : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {F : X → ℕ → ℕ} {K : Set X}

/-- Pointwise lower semicontinuity for each fixed order. -/
def LowerRanks (F : X → ℕ → ℕ) : Prop :=
  ∀ x k, ∀ᶠ y in 𝓝 x, F x k ≤ F y k

namespace LowerRanks

omit [Fintype ι] in
theorem finite (l : LowerRanks F) (x : X) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i, i ≤ k → F x i ≤ F y i := by
  have e : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (k+1), F x i ≤ F y i :=
    (Finset.range _).eventually_all.mpr (fun i _ => l x i)
  exact e.mono fun _ h i hi => h i (Finset.mem_range.mpr (by omega))

omit [Fintype ι] in
theorem improved (l : LowerRanks F) (H : ℕ → ℕ) : IsOpen {x | Better (F x) H} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨k,h,t⟩ := better_iff.mp hx
  filter_upwards [l.finite x k] with y hy
  apply lt_of_not_ge
  intro e
  have q (i : ℕ) (hi : i < k) : H i = F y i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      apply le_antisymm ((h i hi).trans_le (hy i hi.le))
      exact atLeast_iff.mp e i fun j hj => (ih j hj (hj.trans hi)).symm
  exact (t.trans_le (hy _ le_rfl)).not_ge
    (atLeast_iff.mp e k (fun i hi => (q i hi).symm))

theorem near (l : LowerRanks F) (r : ∀ x, Realized ι (F x)) (x : X) :
    ∀ᶠ y in 𝓝 x, AtLeast (F y) (F x) := by
  obtain ⟨k,w⟩ := window ι (F x)
  filter_upwards [l.finite x k] with y hy
  obtain ⟨D,a,e⟩ := r y
  rw [← e] at hy ⊢
  exact w.prefix a fun i hi _ => hy i hi

theorem open_bound (l : LowerRanks F) (r : ∀ x, Realized ι (F x)) (H : ℕ → ℕ) :
    IsOpen {x | AtLeast (F x) H} :=
  isOpen_iff_mem_nhds.mpr fun x hx => (l.near r x).mono fun _ e => e.trans hx

end LowerRanks

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
