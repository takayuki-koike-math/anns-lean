module

public import ANNS.ChapterIII.MarkedCosupport

/-! # ANNS III.2.71–72. Iterated derivative ideals, restriction and detection of maximal order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2220000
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

theorem derivative_zero (I : DefiningIdeal R) : derivativeIdeal I 0 = I := realization I

theorem locus_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (I : DefiningIdeal R) (n : ℕ) :
    locus (extendIdeal i I) n = i.val.base ⁻¹' locus I n := by
  ext y
  let e := openStalk i y
  change (extendIdeal i I).atPoint y ≤ _ ^ n ↔ I.atPoint _ ≤ _ ^ n
  rw [extended_stalk,← map_maximalIdeal_of_surjective e.toRingHom e.surjective,← Ideal.map_pow]
  rw [Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.atPoint (i.val.base y) ≤ J)
    (Ideal.comap_map_of_bijective e.toRingHom e.bijective))

variable (h : IsComplexManifold R) (a : LocallyFinitelyGenerated I.asModule)
include h a

theorem derivative_add (n k : ℕ) :
    derivativeIdeal I (n+k) = derivativeIdeal (derivativeIdeal I n) k := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [derivative_stalk h a,derivative_stalk h (derivative_finite h a n),
    derivative_stalk h a,jet_add]

theorem derivative_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (n : ℕ) :
    derivativeIdeal (extendIdeal i I) n = extendIdeal i (derivativeIdeal I n) := by
  apply DefiningIdeal.ext_stalk
  intro y
  rw [derivative_stalk (OpenRestriction.manifold i h) (extend_finite i a),extended_stalk,
    extended_stalk,derivative_stalk h a]
  exact jet_map (openStalk i y) (compatible i y) _ n

theorem derivative_locus (n k : ℕ) :
    locus (derivativeIdeal I k) (n+1) = locus I (n+1+k) := by
  ext x
  obtain ⟨_,⟨w⟩⟩ := maximal_frame h x
  change (derivativeIdeal I k).atPoint x ≤ _ ^ (n+1) ↔ _
  rw [derivative_stalk h a]
  exact w.powers

theorem derivative_along (hz : Smooth R Z) :
    AlongCenter (derivativeIdeal I k) Z (n+1) ↔ AlongCenter I Z (n+1+k) := by
  rw [centre_iff h (derivative_finite h a k) hz,derivative_locus h a,centre_iff h a hz]

theorem linear_member (hx : x ∈ locus I (n+1)) (hn : x ∉ locus I (n+1+1)) :
    ∃ z ∈ (derivativeIdeal I n).atPoint x, z ∈ maximalIdeal (LocalRing R x) ∧
      z ∉ maximalIdeal (LocalRing R x) ^ 2 := by
  obtain ⟨_,⟨w⟩⟩ := maximal_frame h x
  have ht := w.sharp (D := I.atPoint x) (k := n) hx hn
  rw [derivative_stalk h a]
  by_contra! g
  exact ht.2 fun z hz => g _ hz (ht.1 hz)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
