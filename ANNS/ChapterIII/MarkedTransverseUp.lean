module

public import ANNS.ChapterIII.MarkedScaledDerivative

/-! # ANNS III.2.71–72. Lifting transversality and derivative control simultaneously -/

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

variable {z v : A} {δ : FieldDer α}
open SurfaceDescent (cancel_unit)
variable {H E J F K : Ideal B} {s w : B} {g : FieldDer β}

theorem lift_equation [IsLocalRing B] (hr : s ∈ nonZeroDivisors B)
    (ht : s ∣ g s) (hg : ∀ a, g (f a) = s * f (δ a)) (hu : IsUnit (δ z))
    (e : Ideal.map f (Ideal.span {z}) = Ideal.span {s} * H) (hn : H ≠ ⊤) :
    ∃ w, H = Ideal.span {w} ∧ IsUnit (g w) := by
  rw [Ideal.map_span,image_singleton] at e
  obtain ⟨w,hw,he⟩ := Ideal.mem_span_singleton_mul.mp (show f z ∈ Ideal.span {s} * H by
    rw [← e]; exact Ideal.mem_span_singleton_self _)
  have eq : Ideal.span {s} * H = Ideal.span {s} * Ideal.span {w} := by
    rw [← e,Ideal.span_singleton_mul_span_singleton,he]
  refine ⟨w,?_,?_⟩
  · rw [← divide_cancel hr rfl H,eq,divide_cancel hr rfl]
  obtain ⟨u,hv⟩ := ht
  have t : f (δ z) = g w + u * w := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hr).1
    rw [mul_sub,← hg,← he,g.mul,hv]
    ring
  by_contra hd
  have r : f (δ z) ∈ maximalIdeal B := by
    rw [t]
    exact Ideal.add_mem _ hd (Ideal.mul_mem_left _ u (le_maximalIdeal hn hw))
  exact r (hu.map f)

theorem Transverse.up [IsLocalRing B] (v : Transverse α P D Q) (l : LogLift α β f s)
    (hs : E = Ideal.span {s}) (p : Ideal.map f P = E * H) (hn : H ≠ ⊤)
    (a : Ideal.map f D = E ^ (n+1) * J) (b : Ideal.map f Q = E ^ n * K) :
    Transverse β H J K := by
  subst E
  obtain ⟨d,z,rfl,hu,t⟩ := v
  obtain ⟨g,u,hg⟩ := l.lift d
  obtain ⟨w,e,h⟩ := lift_equation l.regular u hg hu p hn
  exact ⟨g,w,e,h,divided_derivative l.regular u t hg a b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
