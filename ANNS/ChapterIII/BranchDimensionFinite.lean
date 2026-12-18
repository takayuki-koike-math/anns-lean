module

public import ANNS.ChapterIII.OpenGermDimension

/-! # ANNS III.2.44. Every irreducible analytic germ has a natural-number dimension -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

open scoped ENat

theorem Irreducible.finite_dimension (hi : Irreducible R x P) (h : IsComplexSpace R) :
    ∃ n : ℕ, Dimension.ofGerm R x P = n := by
  have := h.noetherian x
  have := hi.prime h
  let Q := LocalRing R x ⧸ germIdeal R x P
  have : Nontrivial Q := inferInstanceAs (Nontrivial (LocalRing R x ⧸ germIdeal R x P))
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk (germIdeal R x P))
    Ideal.Quotient.mk_surjective
  obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := IsLocalRing.maximalIdeal Q))
  refine ⟨n,?_⟩
  change ringKrullDim Q = _
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,← e]
  rfl

theorem Irreducible.mem (hi : Irreducible R x (setGerm R x A)) (h : IsComplexSpace R) : x ∈ A := by
  obtain ⟨U,hx,n,s,he⟩ := equations_iff.mp hi.1
  have hx' : x ∈ (vanishing R A).support := (hi.prime h).ne_top
  refine (he ⟨x,hx⟩).mpr fun i ↦ (vanishing R A).mem_support_iff.mp hx' U hx (s i) ?_
  exact (vanishing_iff _).mpr fun y hy ↦ (he y).mp hy i

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
