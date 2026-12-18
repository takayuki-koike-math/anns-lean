module

public import ANNS.ChapterIII.IrreducibleSpace
public import ANNS.ChapterI.PrimeCodimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # ANNS III.2.40. Dimension after reduction and decomposition, formula (159) -/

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

variable (S : Type) [CommRing S]

theorem quotient_anti {I K : Ideal S} (h : I ≤ K) :
    ringKrullDim (S ⧸ K) ≤ ringKrullDim (S ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

theorem by_minimal_primes :
    ringKrullDim S = ⨆ p : minimalPrimes S, ringKrullDim (S ⧸ p.val) := by
  refine le_antisymm ?_ (iSup_le fun p ↦ ringKrullDim_quotient_le _)
  rw [ringKrullDim,Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun q ↦ ?_
  obtain ⟨p,hp,hpq⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal S) ≤ q.asIdeal)
  have hprime : p.IsPrime := hp.1.1
  refine le_iSup_of_le (⟨p,hp⟩ : minimalPrimes S) ?_
  change _ ≤ ringKrullDim (S ⧸ p)
  rw [ANNS.Codimension.quotient_dimension]
  exact WithBot.coe_le_coe.mpr (Order.coheight_anti (show (⟨p,hprime⟩ : PrimeSpectrum S) ≤ q from hpq))

theorem quotient_nil :
    ringKrullDim S = ringKrullDim (S ⧸ (⊥ : Ideal S).radical) := by
  refine le_antisymm ?_ (ringKrullDim_quotient_le _)
  rw [by_minimal_primes]
  exact iSup_le fun p ↦ quotient_anti S
    ((Ideal.radical_mono (bot_le : (⊥ : Ideal S) ≤ p.val)).trans_eq p.property.1.1.radical)

theorem formula_159 [Nontrivial S] [IsNoetherianRing S] :
    ringKrullDim S = ringKrullDim (S ⧸ (⊥ : Ideal S).radical) ∧
    IsGreatest (Set.range fun p : minimalPrimes S ↦ ringKrullDim (S ⧸ p.val)) (ringKrullDim S) := by
  have : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  have : Finite (minimalPrimes S) := (Ideal.finite_minimalPrimes_of_isNoetherianRing S ⊥).to_subtype
  obtain ⟨p,hp⟩ := Finite.exists_max (fun p : minimalPrimes S ↦ ringKrullDim (S ⧸ p.val))
  exact ⟨quotient_nil S,⟨p,le_antisymm (ringKrullDim_quotient_le _)
    (by rw [by_minimal_primes]; exact iSup_le hp)⟩,
    by rintro _ ⟨q,rfl⟩; exact ringKrullDim_quotient_le _⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
