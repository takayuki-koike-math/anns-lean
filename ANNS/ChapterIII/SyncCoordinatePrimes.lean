module

public import ANNS.ChapterIII.SyncReducedProduct

/-! # ANNS III.2.71–72. Translated coordinate germs are prime or invertible at every point -/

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

def axis (p q : D) (i : Fin n) : LocalRing (model D) q :=
  globalGerm (model D) q (coordSection p i)

theorem axis_eq (p q : D) (i : Fin n) (h : q.val i = p.val i) :
    axis p q i = parameter q i := by
  rw [axis,← coord_germ,coordSection,coordSection,h]

theorem axis_unit (p q : D) (i : Fin n) (h : q.val i ≠ p.val i) :
    IsUnit (axis p q i) := by
  by_contra v
  apply h
  have e := ((model D).germValue_eq_zero q (axis p q i)).mpr v
  rw [axis,coord_value_at] at e
  exact sub_eq_zero.mp e

theorem unit_or_prime (p q : D) (i : Fin n) :
    IsUnit (axis p q i) ∨ Prime (axis p q i) := by
  by_cases h : q.val i = p.val i
  · exact Or.inr (by rw [axis_eq p q i h]; exact Crossings.prime q i)
  · exact Or.inl (axis_unit p q i h)

theorem relative (p q : D) (i j : Fin n) (hne : i ≠ j) :
    IsRelPrime (axis p q i) (axis p q j) := by
  by_cases h : q.val i = p.val i
  · by_cases k : q.val j = p.val j
    · rw [axis_eq p q i h,axis_eq p q j k]
      have := ((corollary_2_5 (example_2_3_domain D)).2 q).2.1
      exact (Crossings.prime q i).irreducible.isRelPrime_iff_not_dvd.mpr
        (Crossings.distinct q i j hne)
    exact (axis_unit p q j k).isRelPrime_right
  exact (axis_unit p q i h).isRelPrime_left

theorem radical_axes (p q : D) (s : Finset (Fin n)) (d : Fin n → ℕ)
    (pos : ∀ i ∈ s, 0 < d i) :
    (Ideal.span {∏ i ∈ s, axis p q i ^ d i}).radical = Ideal.span {∏ i ∈ s, axis p q i} := by
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 (example_2_3_domain D)).2 q
  exact radical_powers _ _ _ pos (unit_or_prime p q) (relative p q)

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
