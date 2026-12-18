module

public import ANNS.ChapterIII.HolomorphicUnitImage

/-! # ANNS III.2.64. Coprime representatives and their independence up to units -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

variable {S : Type} [CommRing S] {a b c d : S} {u v : (FractionRing S)ˣ}

structure ReducedPair (u : (FractionRing S)ˣ) (a b : S) : Prop where
  left : a ∈ S⁰
  right : b ∈ S⁰
  coprime : IsRelPrime a b
  spec : u.val * embed S b = embed S a

theorem ReducedPair.eq (h : ReducedPair u a b) : u = fraction h.left h.right :=
  (fraction_iff _ _).mpr h.spec

variable [IsDomain S] [UniqueFactorizationMonoid S]

theorem exists_pair (u : (FractionRing S)ˣ) : ∃ a b, ReducedPair u a b := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj S⁰ u.val
  change u.val * embed S b.val = embed S a at he
  have ha := (unit_numerator he b.property).mp u.isUnit
  obtain ⟨a',b',c,hc,ea,eb⟩ := UniqueFactorizationMonoid.exists_reduced_factors
    a (mem_nonZeroDivisors_iff_ne_zero.mp ha) b.val
  have h := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have h' := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  rw [← ea,mul_ne_zero_iff] at h
  rw [← eb,mul_ne_zero_iff] at h'
  refine ⟨a',b',mem_nonZeroDivisors_of_ne_zero h.2,mem_nonZeroDivisors_of_ne_zero h'.2,hc,?_⟩
  rw [← ea,← eb,map_mul,map_mul,mul_left_comm] at he
  exact (invertible_iff.mpr (mem_nonZeroDivisors_of_ne_zero h.1)).mul_right_inj.mp he

theorem ReducedPair.compare {v : (FractionRing S)ˣ} (h : ReducedPair u a b)
    (k : ReducedPair v c d) (hh : Associated (a*d) (c*b)) : Associated a c ∧ Associated b d := by
  have h₁ : a ∣ c := h.coprime.dvd_of_dvd_mul_right ((dvd_mul_right a d).trans hh.dvd)
  have h₂ : c ∣ a := k.coprime.dvd_of_dvd_mul_right ((dvd_mul_right c b).trans hh.symm.dvd)
  have h₃ : b ∣ d := h.coprime.symm.dvd_of_dvd_mul_left ((dvd_mul_left b c).trans hh.symm.dvd)
  have h₄ : d ∣ b := k.coprime.symm.dvd_of_dvd_mul_left ((dvd_mul_left d a).trans hh.dvd)
  constructor <;> apply Ideal.span_singleton_eq_span_singleton.mp <;>
    rw [le_antisymm_iff,Ideal.span_singleton_le_span_singleton,Ideal.span_singleton_le_span_singleton]
  · exact ⟨h₂,h₁⟩
  exact ⟨h₄,h₃⟩

theorem ReducedPair.associated (h : ReducedPair u a b) (k : ReducedPair u c d) :
    Associated a c ∧ Associated b d :=
  h.compare k (Associated.of_eq ((cross_iff h.right k.right h.spec k.spec).mp rfl))

omit [IsDomain S] [UniqueFactorizationMonoid S] in
theorem ReducedPair.hol_iff_unit (h : ReducedPair u a b) :
    u.val ∈ range (embed S) ↔ IsUnit b := by
  rw [hol_iff h.right h.spec]
  exact ⟨fun hd ↦ h.coprime hd dvd_rfl,fun hu ↦ hu.dvd⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
