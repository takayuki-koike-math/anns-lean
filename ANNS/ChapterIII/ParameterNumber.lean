module

public import ANNS.ChapterIII.MinimalPrimeDimension

/-! # ANNS III.2.40. The dimension of a Noetherian local ring as the least number of parameters -/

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

namespace Dimension

open Branches
open scoped ENat

open IsLocalRing

variable {S : Type} [CommRing S] [IsLocalRing S] {I : Ideal S}

theorem parameter_iff :
    maximalIdeal S ∈ I.minimalPrimes ↔ I.radical = maximalIdeal S := by
  constructor
  · intro h
    refine le_antisymm ((Ideal.radical_mono h.1.2).trans_eq h.1.1.radical) ?_
    rw [← Ideal.sInf_minimalPrimes]
    exact le_sInf fun p hp ↦ h.2 hp.1 (le_maximalIdeal hp.1.1.ne_top)
  intro h
  rw [← Ideal.radical_minimalPrimes,h,Ideal.minimalPrimes_eq_subsingleton_self]
  rfl

variable [IsNoetherianRing S]

theorem parameters_bound (a : Fin n → S)
    (ha : (Ideal.span (Set.range a)).radical = maximalIdeal S) : ringKrullDim S ≤ n := by
  let t := Finset.univ.image a
  have ht : (t : Set S) = Set.range a := by simp [t]
  have hm : maximalIdeal S ∈ (Ideal.span (t : Set S)).minimalPrimes := by
    rw [parameter_iff,ht,ha]
  have hc : t.card ≤ n := Finset.card_image_le.trans (by simp)
  have he := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr (he.trans (by exact_mod_cast hc))

theorem parameters_exist (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] :
    ∃ (n : ℕ) (a : Fin n → S),
      (Ideal.span (Set.range a)).radical = maximalIdeal S ∧ ringKrullDim S = n := by
  obtain ⟨s,h,hc⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
  let a : Fin s.card → S := fun i ↦ (s.equivFin.symm i).val
  have e : Set.range a = (s : Set S) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (s.equivFin.symm i).property
    intro hz
    exact ⟨s.equivFin ⟨z,hz⟩,congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨z,hz⟩)⟩
  refine ⟨s.card,a,?_,?_⟩
  · rw [e,← parameter_iff]
    exact h
  rw [← maximalIdeal_height_eq_ringKrullDim,← hc]
  rfl

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
