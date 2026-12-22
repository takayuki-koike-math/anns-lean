module

public import ANNS.ChapterIII.SamuelApproxShift

/-! # ANNS III.2.71–72. The shift-stable span of all derivative arrays of an ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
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
variable (w : Axes α ι)

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

namespace Axes

/-- The coefficient-ring span of the Taylor arrays of members of the ideal. -/
def source (I : Ideal A) := Submodule.span A (w.series '' (I : Set A))

theorem series_mem (h : a ∈ I) : w.series a ∈ w.source I :=
  Submodule.subset_span (mem_image_of_mem w.series h)

theorem source_le (c : ∀ a ∈ I, w.series a ∈ M) : w.source I ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,h,rfl⟩
  exact c a h

theorem pushVar_mem (e : t₀ ∈ w.source I) (i : ι) :
    pushVar i t₀ ∈ w.source I := by
  suffices w.source I ≤ (w.source I).comap (pushVar i) from this e
  apply w.source_le
  intro a h
  rw [Submodule.mem_comap,push_series]
  exact (w.source I).sub_mem (w.series_mem (Ideal.mul_mem_left _ _ h))
    ((w.source I).smul_mem _ (w.series_mem h))

theorem push_mem (e : t₀ ∈ w.source I) (t : Multiset ι) : push t t₀ ∈ w.source I := by
  induction t using Multiset.induction_on with
  | empty => rwa [push_zero]
  | cons i t ih => rw [push_step]; exact w.pushVar_mem ih i

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
