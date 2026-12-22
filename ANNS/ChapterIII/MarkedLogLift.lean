module

public import ANNS.ChapterIII.MarkedProductOrder

/-! # ANNS III.2.71–72. Giraud's derivative estimate from logarithmic lifts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable {s w : B} {J E : Ideal B}

/-- Lift each vector field after multiplication by a local equation of the
exceptional divisor. The lifted field is tangent to that divisor. -/
structure LogLift (α : ℂ →+* A) (β : ℂ →+* B) (f : A →+* B) (s : B) : Prop where
  regular : s ∈ nonZeroDivisors B
  lift : ∀ d : FieldDer α, ∃ g : FieldDer β, s ∣ g s ∧ ∀ a, g (f a) = s * f (d a)

namespace LogLift

variable (h : LogLift α β f s)
include h

theorem chain (d : FieldDer α) (ha : f a = s ^ (n+1) * w) :
    ∃ z ∈ jac β w, s ^ n * z = f (d a) := by
  obtain ⟨g,⟨u,hu⟩,hg⟩ := h.lift d
  refine ⟨g w + ((↑(n+1 : ℕ) * u) * w), (jac β w).add_mem (differential g w)
    ((jac β w).mul_mem_left _ (equation β w)),?_⟩
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp h.regular).1
  rw [mul_sub,← hg,ha,g.mul,g.pow,hu]
  ring

theorem first (e : Ideal.map f D ≤ Ideal.span {s ^ (n+1)} * J) :
    Ideal.map f (diff α D) ≤ Ideal.span {s ^ n} * diff β J := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply diff_le
  · intro a ha
    obtain ⟨w,hw,hw'⟩ := Ideal.mem_span_singleton_mul.mp (e (Ideal.mem_map_of_mem f ha))
    exact Ideal.mem_span_singleton_mul.mpr ⟨s*w,Ideal.mul_mem_left _ _ (sub_diff β _ hw),
      by rw [← mul_assoc,← pow_succ,hw']⟩
  intro a ha d
  obtain ⟨w,hw,hw'⟩ := Ideal.mem_span_singleton_mul.mp (e (Ideal.mem_map_of_mem f ha))
  obtain ⟨z,hz,he⟩ := h.chain d hw'.symm
  exact Ideal.mem_span_singleton_mul.mpr ⟨z,jac_sub β hw hz,he⟩

theorem iterate (e : Ideal.map f D ≤ Ideal.span {s ^ (n+k)} * J) :
    Ideal.map f (jet α D k) ≤ Ideal.span {s ^ n} * jet β J k := by
  induction k generalizing n with
  | zero => exact e
  | succ k ih =>
    rw [jet,jet]
    exact h.first (ih (n := n+1) (by rw [show n+1+k = n+(k+1) by omega]; exact e))

theorem compare (hs : E = Ideal.span {s}) (e : Ideal.map f D ≤ E ^ (n+k) * J) :
    Ideal.map f (jet α D k) ≤ E ^ n * jet β J k := by
  rw [hs,Ideal.span_singleton_pow] at e ⊢
  exact h.iterate e

end LogLift

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
