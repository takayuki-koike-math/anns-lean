module

public import ANNS.ChapterIII.SamuelUniformSize

/-! # ANNS III.2.71–72. Recognition of each rank inequality by a minor ideal -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
    (w : Axes α ι) (o : MonomialOrder ι)

theorem Axes.no_minor_choice [Fintype σ] [dec : DecidableEq σ]
    (w : Axes α ι) {p : σ → Multiset ι} {z : σ → A}
    (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I)
    (h : profile α I k < Fintype.card σ) :
    (w.table p z).det ∈ maximalIdeal A := by
  have t : dec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [t]
  exact w.no_minor hp hz h

include w o

theorem minorIdeal_small (I : Ideal A) (k m : ℕ) :
    minorIdeal α I k m (m*k) ≤ maximalIdeal A ↔ profile α I k < m := by
  rw [w.intrinsic,Axes.minors_le_of_matrix]
  constructor
  · intro h
    by_contra! b
    obtain ⟨q,z,hq,hz,l⟩ := w.smaller_minor o b
    exact h q z hq hz (grade_bound q hq) l
  intro l q z hq hz _
  exact w.no_minor_choice hq hz (by simpa using l)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
