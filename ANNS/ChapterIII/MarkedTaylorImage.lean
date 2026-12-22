module

public import ANNS.ChapterIII.MarkedTaylorFormula

/-! # ANNS III.2.71–72. Apply the finite formula to maps of ideals and to congruence on the whole local ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor

open Set IsLocalRing
open scoped Classical
open SurfaceDescent SurfaceDescent.Curve

variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {P : Ideal A}
    {I J : Ideal B} {ι : Type} [Fintype ι]
    {n m k : ℕ} {x y : A}

variable (w : Frame α P ι) (f g : A →+* B)

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]

theorem congruent (w : Frame α (maximalIdeal A) ι)
    (c : Coeff α) (e : ∀ b, f (α b) = g (α b))
    (u : ∀ i, g (w.coord i) ∈ maximalIdeal B)
    (v : ∀ i, offset w f g i ∈ J) (a : A) : f a - g a ∈ J := by
  simpa only [Finset.sum_range_one,term,pow_one] using formula f g w c e u v 1 a

theorem map_le (w : Frame α (maximalIdeal A) ι)
    (c : Coeff α) (e : ∀ b, f (α b) = g (α b))
    (u : ∀ i, g (w.coord i) ∈ maximalIdeal B)
    (v : ∀ i, offset w f g i ∈ J) {D : Ideal A} (n : ℕ)
    (h : J ^ n ≤ I) (a : ∀ j < n, Ideal.map g (jet α D j) * J ^ j ≤ I) :
    Ideal.map f D ≤ I := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have t := h (formula f g w c e u v n x)
  have k : ∑ j ∈ Finset.range n, term w f g j x ∈ I :=
    Ideal.sum_mem _ fun j hj => a j (Finset.mem_range.mp hj) (term_ideal w f g hx v j)
  exact show f x ∈ I by simpa only [sub_add_cancel] using I.add_mem t k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
