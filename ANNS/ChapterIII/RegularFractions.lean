module

public import ANNS.ChapterIII.CoprimeSections
public import ANNS.ChapterIII.RegularComponentsTest
public import Mathlib.RingTheory.Localization.FractionRing

/-! # ANNS III.2.64. Total quotient rings, regular denominators and units -/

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

variable {S : Type} [CommRing S] {a b c d : S} {u v : FractionRing S}

abbrev embed (S : Type) [CommRing S] := algebraMap S (FractionRing S)

theorem injective (S : Type) [CommRing S] : Function.Injective (embed S) :=
  IsFractionRing.injective S _

theorem invertible_iff : IsUnit (embed S b) ↔ b ∈ S⁰ :=
  ⟨fun h ↦ mem_nonZeroDivisors_of_injective (injective S) h.mem_nonZeroDivisors,
    fun h ↦ IsLocalization.map_units _ (⟨b,h⟩ : S⁰)⟩

def ratio (a : S) (hb : b ∈ S⁰) : FractionRing S :=
  IsLocalization.mk' _ a (⟨b,hb⟩ : S⁰)

theorem ratio_spec (a : S) (hb : b ∈ S⁰) :
    ratio a hb * embed S b = embed S a := IsLocalization.mk'_spec _ _ _

theorem ratio_iff (hb : b ∈ S⁰) :
    u = ratio a hb ↔ u * embed S b = embed S a :=
  IsLocalization.eq_mk'_iff_mul_eq

theorem unit_numerator (he : u * embed S b = embed S a) (hb : b ∈ S⁰) :
    IsUnit u ↔ a ∈ S⁰ := by
  rw [← invertible_iff,← he]
  exact ⟨fun hu ↦ hu.mul (invertible_iff.mpr hb),isUnit_of_mul_isUnit_left⟩

theorem cross_iff (hb : b ∈ S⁰) (hd : d ∈ S⁰)
    (hu : u * embed S b = embed S a) (hv : v * embed S d = embed S c) :
    u = v ↔ a*d = c*b := by
  rw [← (injective S).eq_iff,map_mul,map_mul,← hu,← hv,mul_assoc,mul_assoc,
    mul_comm (embed S d) (embed S b)]
  exact (IsUnit.mul_left_inj ((invertible_iff.mpr hb).mul (invertible_iff.mpr hd))).symm

theorem hol_iff (hb : b ∈ S⁰) (hu : u * embed S b = embed S a) :
    u ∈ range (embed S) ↔ b ∣ a := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,(injective S) (by rw [mul_comm b,map_mul,hu])⟩
  rintro ⟨w,rfl⟩
  exact ⟨w, (invertible_iff.mpr hb).mul_left_inj.mp (by rw [hu,← map_mul,mul_comm])⟩

def unitOf (hb : b ∈ S⁰) : (FractionRing S)ˣ := (invertible_iff.mpr hb).unit

def fraction (ha : a ∈ S⁰) (hb : b ∈ S⁰) : (FractionRing S)ˣ :=
  unitOf ha / unitOf hb

theorem fraction_spec (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    (fraction ha hb).val * embed S b = embed S a :=
  congrArg Units.val (div_mul_cancel (unitOf ha) (unitOf hb))

theorem fraction_iff {w : (FractionRing S)ˣ} (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    w = fraction ha hb ↔ w.val * embed S b = embed S a :=
  ⟨fun he ↦ he.symm ▸ fraction_spec ha hb,fun he ↦
    Units.ext ((invertible_iff.mpr hb).mul_left_inj.mp (he.trans (fraction_spec ha hb).symm))⟩

theorem scaled (hu : u * embed S b = embed S a) (hv : v * embed S d = embed S c) :
    (u*v) * embed S (b*d) = embed S (a*c) := by
  rw [map_mul,map_mul,← hu,← hv]
  ring

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
