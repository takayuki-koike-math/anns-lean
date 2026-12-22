module

public import ANNS.ChapterIII.SyncOrderedResolutionTheorem

/-! # ANNS III.2.71–72. The radical of a product of powers in a crossing chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

/-- Factors invertible at the test point contribute nothing to the
radical. The other factors are prime, and are pairwise relatively prime
in the divisibility sense. They need not generate comaximal ideals. -/
theorem radical_powers {S ι : Type} [CommRing S] [IsDomain S] [DecompositionMonoid S]
    (p : ι → S) (s : Finset ι) (d : ι → ℕ)
    (pos : ∀ i ∈ s, 0 < d i) (v : ∀ i, IsUnit (p i) ∨ Prime (p i))
    (r : ∀ i j, i ≠ j → IsRelPrime (p i) (p j)) :
    (Ideal.span {∏ i ∈ s, p i ^ d i}).radical = Ideal.span {∏ i ∈ s, p i} := by
  apply le_antisymm
  · rintro z ⟨m,h⟩
    rw [Ideal.mem_span_singleton] at h ⊢
    refine Finset.prod_dvd_of_isRelPrime (fun i _ j _ ne => r i j ne) ?_
    intro i hi
    rcases v i with hu | hp
    · exact hu.dvd
    exact hp.dvd_of_dvd_pow (((dvd_pow_self (p i) (pos i hi).ne').trans
      (Finset.dvd_prod_of_mem (fun j => p j ^ d j) hi)).trans h)
  rw [Ideal.span_singleton_le_iff_mem]
  refine ⟨s.sup d,?_⟩
  rw [Ideal.mem_span_singleton,← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => pow_dvd_pow _ (Finset.le_sup hi)

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
