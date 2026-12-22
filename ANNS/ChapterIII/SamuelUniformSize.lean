module

public import ANNS.ChapterIII.SamuelDescendingTests

/-! # ANNS III.2.71–72. Unit minors of every size up to the rank -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

theorem grade_bound (q : Fin m → Multiset ι) (l : ∀ i, (q i).card ≤ k) :
    grade q ≤ m*k := by
  have e := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => l i)
  simpa [grade,Finset.sum_const,smul_eq_mul] using e

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
    (w : Axes α ι) (o : MonomialOrder ι)

namespace Axes

include o in
theorem smaller_minor (b₀ : m ≤ profile α I k) :
    ∃ (q : Fin m → Multiset ι) (z : Fin m → A),
      (∀ i, (q i).card ≤ k) ∧ (∀ j, z j ∈ I) ∧ IsUnit (w.table q z).det := by
  rw [w.profile_eq o] at b₀
  have e : Fintype.card (Fin m) ≤ Fintype.card (Positions (w.diagram o I) k) :=
    (Fintype.card_fin _).le.trans b₀
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le e
  obtain ⟨a,h,t⟩ := w.pivots o I k
  refine ⟨fun i => slot (g i),fun j => a (g j),fun i => (g i).val.property,
    fun j => h (g j),?_⟩
  apply table_unit
  intro i j
  exact (t _ _).trans (by simp [g.injective.eq_iff])

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
