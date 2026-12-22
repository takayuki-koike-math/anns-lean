module

public import ANNS.ChapterIII.MarkedRouteTransverse

/-! # ANNS III.2.71–72. Orders on a quotient and the ambient order criterion from a transverse derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

theorem restriction_order (i : T ⟶ R) (y : T.space)
    (v : Function.Surjective (Pullback.sharp i y)) (A : FiniteIdeal R) (n : ℕ) :
    y ∈ locus (A.pull i).ideal n ↔ A.atPoint (i.val.base y) ≤
      maximalIdeal (LocalRing R (i.val.base y)) ^ n ⊔ RingHom.ker (Pullback.sharp i y) := by
  change (A.pull i).atPoint y ≤ _ ^ n ↔ _
  rw [FiniteIdeal.pull_at,← map_maximalIdeal_of_surjective _ v,← Ideal.map_pow,
    Ideal.map_le_iff_le_comap,Ideal.comap_map_of_surjective _ v,← RingHom.ker_eq_comap_bot]

theorem restriction_at (M A : FiniteIdeal R) (y : M.ideal.base) (n : ℕ) :
    y ∈ locus (A.pull M.ideal.inclusionMap).ideal n ↔ A.atPoint y.val ≤
      maximalIdeal (LocalRing R y.val) ^ n ⊔ M.atPoint y.val := by
  rw [restriction_order M.ideal.inclusionMap y (ClosedEmbedding.surjective M.ideal.presentation y) A n]
  exact iff_of_eq (congrArg (fun J => A.atPoint y.val ≤
    maximalIdeal (LocalRing R y.val) ^ n ⊔ J) (M.ideal.germRestrict_ker y))

theorem transverse_iff (h : IsComplexManifold R)
    (t : TransverseAlong M A B) (e : B ≤ A.derived h 1) (hn : 0 < n)
    (y : M.ideal.base) :
    y.val ∈ locus A.ideal (n+1) ↔
      y ∈ locus (A.pull M.ideal.inclusionMap).ideal (n+1) ∧ y.val ∈ locus B.ideal n := by
  rw [restriction_at]
  constructor
  · intro hx
    refine ⟨(show A.atPoint _ ≤ _ from hx).trans le_sup_left,?_⟩
    exact FiniteIdeal.loci e n ((A.derived_locus h hn 1).ge hx)
  rintro ⟨v,u⟩
  exact (t _ y.property).detect (M.ideal.mem_support.mp y.property) v u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
