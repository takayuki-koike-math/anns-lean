module

public import ANNS.ChapterIII.SurfaceJacobianParameter

/-! # ANNS III.2.71–72. A finite Jacobian excludes repeated factors on a factorial surface -/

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
variable [IsLocalRing A] [IsLocalRing B]

theorem linear_irreducible (ha : a ∈ maximalIdeal A) (hb : a ∉ maximalIdeal A ^ 2) :
    _root_.Irreducible a := by
  refine ⟨ha,?_⟩
  intro u v he
  by_cases hu : IsUnit u
  · exact Or.inl hu
  right
  by_contra hv
  apply hb
  rw [he,pow_two]
  exact Ideal.mul_mem_mul (show u ∈ maximalIdeal A from hu)
    (show v ∈ maximalIdeal A from hv)

theorem Partials.first_irreducible (d : Partials α x y) (hx : x ∈ maximalIdeal A) :
    _root_.Irreducible x := by
  apply linear_irreducible hx
  intro he
  have hm := d.dx.estimate (n := 1) he
  rw [d.xx,pow_one] at hm
  exact (show ¬ IsUnit (1 : A) from hm) isUnit_one

theorem HasFrame.not_principal (hf : HasFrame α) (ha : a ∈ maximalIdeal A) :
    ¬ maximalIdeal A ≤ Ideal.span {a} := by
  obtain ⟨u,v,he,⟨d⟩⟩ := hf
  have hu : u ∈ maximalIdeal A := by rw [he]; exact Ideal.subset_span (by simp)
  have hv : v ∈ maximalIdeal A := by rw [he]; exact Ideal.subset_span (by simp)
  intro h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (h hu)
  have hb' := ((d.first_irreducible hu).isUnit_or_isUnit hb).resolve_left ha
  have hm : a ∈ Ideal.span {u} := by
    apply cancel_unit hb'
    rw [← hb]
    exact Ideal.mem_span_singleton_self _
  apply d.independent hu 1
  rw [pow_one]
  exact (Ideal.span_singleton_le_iff_mem _).mpr hm (h hv)

omit [IsLocalRing A] in
theorem double_factor {p : A} (h : p*p ∣ a) : jac α a ≤ Ideal.span {p} := by
  apply (jac_mono h).trans
  apply jac_le (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  intro d
  rw [d.mul]
  exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

variable [UniqueFactorizationMonoid A]

theorem reduced_of_isolated (hf : HasFrame α) (hn : a ≠ 0)
    (hi : maximalIdeal A ≤ (jac α a).radical) : (Ideal.span {a}).IsRadical := by
  have hs : Squarefree a := by
    apply (squarefree_iff_no_irreducibles hn).mpr
    intro p hp he
    have hl := hi.trans (Ideal.radical_mono (double_factor he))
    rw [((Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime).isRadical.radical] at hl
    exact hf.not_principal hp.not_isUnit hl
  rintro z ⟨n,he⟩
  exact Ideal.mem_span_singleton.mpr (hs.isRadical n z (Ideal.mem_span_singleton.mp he))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
