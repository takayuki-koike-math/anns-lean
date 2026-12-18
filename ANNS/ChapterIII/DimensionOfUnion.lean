module

public import ANNS.ChapterIII.DimensionReduction

/-! # ANNS III.2.41. Dimension of unions, including a component absent at the point -/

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

theorem quotient_factor_le {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (hf : Function.Surjective f) (I : Ideal S) (hi : I ≤ RingHom.ker f) :
    ringKrullDim T ≤ ringKrullDim (S ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.lift I f hi)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ hf)

theorem quotient_inf {S : Type} [CommRing S] (I K : Ideal S) :
    ringKrullDim (S ⧸ (I ⊓ K)) = max (ringKrullDim (S ⧸ I)) (ringKrullDim (S ⧸ K)) := by
  refine le_antisymm ?_ (max_le (quotient_anti S inf_le_left) (quotient_anti S inf_le_right))
  rw [by_minimal_primes]
  apply iSup_le
  intro p
  have : p.val.IsPrime := p.property.1.1
  let f := (Ideal.Quotient.mk p.val).comp (Ideal.Quotient.mk (I ⊓ K))
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have e : I ⊓ K ≤ RingHom.ker f := by
    intro a ha
    change Ideal.Quotient.mk p.val (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  rcases (RingHom.ker_isPrime f).inf_le.mp e with h|h
  · exact le_max_of_le_left (quotient_factor_le f hf I h)
  exact le_max_of_le_right (quotient_factor_le f hf K h)

theorem germ_sup (h : IsComplexSpace R) (P Q : SetGerm R x) :
    ofGerm R x (P ⊔ Q) = max (ofGerm R x P) (ofGerm R x Q) := by
  rw [ofGerm,ideal_sup h,quotient_inf]
  rfl

theorem union (h : IsComplexSpace R) (x : R.space) (A B : Set R.space) :
    ofGerm R x (setGerm R x (A ∪ B)) =
      max (ofGerm R x (setGerm R x A)) (ofGerm R x (setGerm R x B)) := by
  rw [set_union,germ_sup h]

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
