module

public import ANNS.ChapterIII.CenterIdealExceptional

/-! # ANNS III.2.71–72. Reductions of powers of the ideal of a center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open PointPrincipal IsLocalRing
open scoped nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {P D : Ideal A} {m r n : ℕ}

/-- A uniform exponent is unnecessary. The condition will be used stalk by stalk. -/
def Reduces (D P : Ideal A) (m : ℕ) : Prop :=
  D ≤ P ^ m ∧ ∃ r : ℕ, P ^ (m+r) ≤ D * P ^ r

theorem Reduces.power (he : D = P ^ m) : Reduces D P m :=
  ⟨he.le,0,by rw [he,pow_add]⟩

theorem Reduces.map (h : Reduces D P m) (f : A →+* B) :
    Reduces (Ideal.map f D) (Ideal.map f P) m := by
  obtain ⟨hd,r,hr⟩ := h
  have hl := Ideal.map_mono (f := f) hd
  have hu := Ideal.map_mono (f := f) hr
  rw [Ideal.map_pow] at hl
  rw [Ideal.map_pow,Ideal.map_mul,Ideal.map_pow] at hu
  exact ⟨hl,r,hu⟩

theorem Reduces.equality [IsDomain B] (h : Reduces D P m) (f : A →+* B)
    (hp : (Ideal.map f P).IsPrincipal) (hn : Ideal.map f P ≠ ⊥) :
    Ideal.map f D = Ideal.map f P ^ m :=
  equality_of_principal hp hn (h.map f).1 (h.map f).2

theorem Reduces.from_point [IsLocalRing A] (h : ReducesPower D m) :
    Reduces D (maximalIdeal A) m := h

/-- For a spanning tuple of a nonzero principal ideal, divide all entries by
one of the entries. The quotient tuple has a coordinate equal to one. -/
theorem normalized [IsDomain B] [IsLocalRing B] (v : Fin r → B)
    (hp : (Ideal.span (range v)).IsPrincipal) (hn : Ideal.span (range v) ≠ ⊥) :
    ∃ (t : B) (w : Fin r → B), Ideal.span (range v) = Ideal.span {t} ∧
      v = t • w ∧ ∃ i, w i = 1 := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp hp
  change Ideal.span (range v) = Ideal.span {a} at ha
  have h : a ≠ 0 := fun e => hn (ha.trans (Ideal.span_singleton_eq_bot.mpr e))
  obtain ⟨i,hi⟩ := Coordinates.pivot v (mem_nonZeroDivisors_of_ne_zero h) ha
  choose w hw using hi
  have he : Ideal.span (range v) = Ideal.span {v i} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (singleton_subset_iff.mpr (mem_range_self i)))
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨_,hw j⟩
  have hv : v i ≠ 0 := fun e => hn (he.trans (Ideal.span_singleton_eq_bot.mpr e))
  exact ⟨_,w,he,funext hw,i,mul_left_cancel₀ hv ((hw i).symm.trans (mul_one _).symm)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
