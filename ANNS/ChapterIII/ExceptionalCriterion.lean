module

public import ANNS.ChapterIII.ExceptionalNeighbourhoods

/-! # ANNS III.2.186–187. Intrinsic characterization by finite cohomology near the set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

/-- This criterion is unconditional. The comparison with strong
    1-convexity requires analytic input and is not part of this equivalence. -/
theorem iff_basis (m : IsComplexManifold R) (p : Candidate R A) :
    IsExceptional R A ↔ Basis R A := by
  refine ⟨?_,of_basis m p⟩
  rintro ⟨_,_,T,f,q⟩
  exact q.basis (example_2_31_i m)

/-- The very same neighbourhoods may be required to work for all q > 0. -/
theorem iff_all_positive (m : IsComplexManifold R) (p : Candidate R A) :
    IsExceptional R A ↔ ∀ V : Opens R.space, A ⊆ V →
      ∃ U : Opens R.space, U ≤ V ∧ A ⊆ U ∧
        ∀ q : ℕ, 0 < q → FiniteDegree (R.restrict U) q := by
  constructor
  · rintro ⟨_,_,T,f,d⟩ V l
    exact d.cofinal (example_2_31_i m) l
  intro i
  apply (iff_basis m p).mpr
  intro V l
  obtain ⟨U,j,a,w⟩ := i V l
  exact ⟨U,j,a,w 1 Nat.one_pos⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional
