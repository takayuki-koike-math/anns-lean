module

public import ANNS.ChapterIII.SurfaceJacobianSharp

/-! # ANNS III.2.71–72. Finite Jacobian colength for reduced plane curve equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

theorem simple_factor [IsDomain A] {p c : A} (hp : Prime p) (hn : p*c ≠ 0)
    (hr : (Ideal.span {p*c}).IsRadical) : ¬ p ∣ c := by
  rintro ⟨r,he⟩
  have hc : c ∈ Ideal.span {p*c} := by
    rw [← hr.radical]
    refine ⟨2,Ideal.mem_span_singleton.mpr ⟨r,?_⟩⟩
    calc c ^ 2 = c * (p * r) := by rw [← he,pow_two]
         _ = p * c * r := by ring
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp hc
  apply hp.not_isUnit
  exact isUnit_of_dvd_one ⟨q,mul_left_cancel₀ (right_ne_zero_of_mul hn)
    (show c * 1 = c * (p*q) by rw [mul_one,mul_left_comm,← mul_assoc,← hq])⟩

variable [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]

theorem no_common_prime (hf : HasFrame α) (hn : a ≠ 0)
    (hr : (Ideal.span {a}).IsRadical) {p : A} (hp : Prime p) :
    ¬ jac α a ≤ Ideal.span {p} := by
  intro he
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (he (equation α a))
  obtain ⟨d,hd⟩ := derivative_not_dvd hf hp.ne_zero hp.not_isUnit
  have hm := he (differential d (p*c))
  rw [d.mul] at hm
  have h := (Ideal.span {p}).sub_mem hm
    (Ideal.mul_mem_right (d c) _ (Ideal.mem_span_singleton_self p))
  rw [add_sub_cancel_left] at h
  exact (hp.dvd_or_dvd (Ideal.mem_span_singleton.mp h)).elim (simple_factor hp hn hr) hd

variable [UniqueFactorizationMonoid A]

theorem jac_isolated (hf : HasFrame α) (hd : ringKrullDim A ≤ 2)
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) : maximalIdeal A ≤ (jac α a).radical := by
  by_contra hm
  have hne : jac α a ≠ ⊥ := by
    intro h
    have ha := equation α a
    rw [h,Ideal.mem_bot] at ha
    exact hn ha
  obtain ⟨p,hp,h⟩ := has_prime_factor hd hne hm
  exact no_common_prime hf hn hr hp h

theorem jac_finite (hf : HasFrame α) (hd : ringKrullDim A ≤ 2)
    (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) :
    Module.length A (A ⧸ jac α a) < ⊤ := by
  rw [quotient_length]
  exact finite_colength (jac_isolated hf hd hn hr)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
