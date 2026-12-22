module

public import ANNS.ChapterIII.LocalCrossingUp

/-! # ANNS III.2.71–72. Full inverse images along a stage with center in the current singular locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

theorem singular_off (d : Over π Z) (hy : π.val.base y ∉ Z) :
    y ∈ singular T ↔ π.val.base y ∈ singular R :=
  not_congr (exists_congr fun _ => RegularCenter.away_iff d.away hy)

theorem singular_above (d : Over π Z) (hs : Z ⊆ singular R) :
    singular T ⊆ π.val.base ⁻¹' singular R := by
  intro y hy
  by_cases e : π.val.base y ∈ Z
  · exact hs e
  exact (singular_off d e).mp hy

theorem inverse_singular (d : Over π Z) (hs : Z ⊆ singular R) :
    π.val.base ⁻¹' singular R = singular T ∪ π.val.base ⁻¹' Z := by
  refine Subset.antisymm ?_ (union_subset (singular_above d hs) (preimage_mono hs))
  intro y hy
  by_cases e : π.val.base y ∈ Z
  · exact Or.inr e
  exact Or.inl ((singular_off d e).mpr hy)

def tracked (E : σ → Set R.space) : Set R.space :=
  singular R ∪ {x | ∃ j, x ∈ E j}

theorem tracked_eq (d : Over π Z) (hs : Z ⊆ singular R) (E : σ → Set R.space) :
    π.val.base ⁻¹' tracked E = tracked (newMarks π Z E) := by
  rw [tracked,preimage_union,inverse_singular d hs]
  ext y
  constructor
  · rintro ((hy|hy)|⟨j,hj⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨none,hy⟩
    exact Or.inr ⟨some j,hj⟩
  rintro (hy|⟨_|j,hj⟩)
  · exact Or.inl (Or.inl hy)
  · exact Or.inl (Or.inr hj)
  exact Or.inr ⟨j,hj⟩

theorem start (R : LocRingSpC) : tracked (noMarks R) = singular R := by
  ext p
  exact ⟨fun h => h.elim id fun ⟨j,_⟩ => j.elim,Or.inl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
