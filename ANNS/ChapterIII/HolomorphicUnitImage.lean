module

public import ANNS.ChapterIII.MeromorphicUnits
public import ANNS.ChapterIII.NoLocalPoles

/-! # ANNS III.2.64. The image of holomorphic units, locally and globally -/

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

variable {S : Type} [CommRing S]

def unitMap (S : Type) [CommRing S] : Sˣ →* (FractionRing S)ˣ :=
  Units.map (embed S).toMonoidHom

theorem unit_range {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hi : Function.Injective φ) (u : Bˣ) :
    u ∈ (Units.map φ.toMonoidHom).range ↔ u.val ∈ range φ ∧ (u⁻¹).val ∈ range φ := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v.val,rfl⟩,⟨(v⁻¹).val,rfl⟩⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have e : a*b = 1 := hi (by rw [map_mul,ha,hb,map_one]; exact u.val_inv)
  exact ⟨⟨a,b,e,(mul_comm _ _).trans e⟩,Units.ext ha⟩

theorem unitMap_iff (u : (FractionRing S)ˣ) :
    u ∈ (unitMap S).range ↔ u.val ∈ range (embed S) ∧ (u⁻¹).val ∈ range (embed S) :=
  unit_range (injective S) u

def holUnits (R : LocRingSpC) (U : Opens R.space) : (Sections R.space U)ˣ →* (M R U)ˣ :=
  Units.map (incl R U).toMonoidHom

theorem holUnits_injective (R : LocRingSpC) (U : Opens R.space) :
    Function.Injective (holUnits R U) :=
  fun _ _ he ↦ Units.ext (incl_injective R U (congrArg Units.val he))

theorem holUnits_iff (f : (M R U)ˣ) :
    f ∈ (holUnits R U).range ↔ Holomorphic f.val ∧ Holomorphic (f⁻¹).val :=
  unit_range (incl_injective R U) f

theorem holUnits_local (f : (M R U)ˣ) :
    f ∈ (holUnits R U).range ↔ ∀ p : U, atUnit R p f ∈ (unitMap _).range := by
  rw [holUnits_iff,holomorphic_iff,holomorphic_iff,← forall_and]
  exact forall_congr' fun p ↦ (unitMap_iff (atUnit R p f)).symm

theorem restrict_holUnits (i : V ≤ U) (f : (Sections R.space U)ˣ) :
    resUnit i (holUnits R U f) = holUnits R V (Units.map (cut i).toMonoidHom f) :=
  Units.ext (incl_cut i f.val)

theorem unit_ratio_iff {a b : S} (ha : a ∈ S⁰) (hb : b ∈ S⁰) :
    fraction ha hb ∈ (unitMap S).range ↔ Associated a b := by
  constructor
  · rintro ⟨u,he⟩
    have h' : embed S (u.val * b) = embed S a := by
      rw [map_mul]
      exact (fraction_iff ha hb).mp he
    exact Associated.symm ⟨u,(mul_comm _ _).trans ((injective S) h')⟩
  intro h
  obtain ⟨u,hu⟩ := h.symm
  refine ⟨u,(fraction_iff _ _).mpr ?_⟩
  change embed S u.val * embed S b = _
  rw [← map_mul,mul_comm,hu]

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
