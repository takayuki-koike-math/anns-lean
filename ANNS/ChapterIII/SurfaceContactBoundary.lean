module

public import ANNS.ChapterIII.SurfaceContactSquare

/-! # ANNS III.2.71–72. A surviving contact with a smooth old boundary gives a double boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {a b x y z : A} {s t v w u : B}
  {f : A →+* B} {J K : Ideal A} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing B] in
theorem divides_prime_power [IsDomain B] (hp : Prime s) (hv : ¬ s ∣ v)
    (h : v ∣ s ^ n) : IsUnit v := by
  induction n with
  | zero => rw [pow_zero] at h; exact isUnit_of_dvd_one h
  | succ n ih =>
    obtain ⟨r,hr⟩ := h
    rw [pow_succ'] at hr
    obtain ⟨b,rfl⟩ := (hp.dvd_or_dvd (show s ∣ v*r from ⟨_,hr.symm⟩)).resolve_left hv
    rw [mul_left_comm v] at hr
    exact ih ⟨b,mul_left_cancel₀ hp.ne_zero hr⟩

def boundaryPair (s w v : B) : Ideal B :=
  Ideal.span {w} ⊔ (Ideal.span {s*v}).radical

theorem boundary_square [IsDomain B] (hp : Prime s) (hn : ¬ s ∣ v)
    (hm : maximalIdeal B ≤ Ideal.span {s,w}) (ht : ¬ maximalIdeal B ≤ boundaryPair s w v) :
    (Ideal.span {s*v}).radical ≤ maximalIdeal B ^ 2 := by
  have hv : ¬ IsUnit v := by
    intro hu
    apply ht
    apply hm.trans
    rw [Ideal.span_insert]
    apply sup_le _ le_sup_left
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_sup_right
    apply Ideal.le_radical
    exact cancel_unit hu (Ideal.mem_span_singleton_self _)
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.radical_mul,
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical.radical]
  intro z hz
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hz.1
  have hu : r ∈ maximalIdeal B := by
    change ¬ IsUnit r
    intro h
    have he : s ∈ (Ideal.span {v}).radical :=
      cancel_unit h (by rw [← hr]; exact hz.2)
    obtain ⟨n,he⟩ := he
    exact hv (divides_prime_power hp hn (Ideal.mem_span_singleton.mp he))
  rw [hr,pow_two]
  exact Ideal.mul_mem_mul (show s ∈ maximalIdeal B from hp.not_isUnit) hu

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
