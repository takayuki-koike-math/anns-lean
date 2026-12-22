module

public import ANNS.ChapterIII.MarkedTaylorRemainder

/-! # ANNS III.2.71–72. An additive error bound by Nakayama's lemma in the target ring. -/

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

/-- It suffices to control the error on multiples of parameters. The ideal of
all errors is finitely generated in the target, so Nakayama applies. -/
theorem on_parameters (c : Coeff α) {s : ι → A}
    (v : maximalIdeal A = Ideal.span (range s)) (h : A →+ B)
    (z : ∀ b, h (α b) = 0)
    (t : ∀ i a, h (s i * a) ∈ J ⊔ maximalIdeal B * Ideal.span (range h)) :
    ∀ a, h a ∈ J := by
  let L := Ideal.span (range h)
  have u : L ≤ J ⊔ maximalIdeal B * L := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := c a
    rw [v] at hb
    obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
    have e : h a = h (a - α b) := by rw [map_sub,z,sub_zero]
    rw [e,← hq,map_sum]
    apply Ideal.sum_mem
    intro j _
    rw [mul_comm (q j) (s j)]
    exact t _ _
  have p : L ≤ J := by
    apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian L)
      (ringJacobson_eq_maximalIdeal B).ge
    exact u
  exact fun a => p (Ideal.subset_span (mem_range_self a))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
