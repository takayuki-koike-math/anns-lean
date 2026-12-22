module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictOpen

/-! # ANNS III.2.71–72. Transport of the maximum stratum and invertibility along each permissible sequence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Reduction
open SurfaceDescent.Curve SurfaceDescent
open scoped ENat
variable {A B : FiniteIdeal R} {D E : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space} {K Z₀ : Set R.space}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
open Dimension
open PointPrincipal
open Components
open Branches

theorem Route.Follow.carrier_subset (f : r.Follow A n D) (h : IsComplexManifold R)
    {q : D.carrierSpace ⟶ A.carrierSpace} (e : q ≫ A.embed = D.embed ≫ π)
    {W : Set A.carrierSpace.space} (a : A.embed.val.base ⁻¹' locus A.ideal n ⊆ W) :
    D.embed.val.base ⁻¹' locus D.ideal n ⊆ q.val.base ⁻¹' W := by
  intro y hy
  apply a
  change A.embed.val.base (q.val.base y) ∈ locus A.ideal n
  rw [map_comp _ _ e y]
  exact f.loci h hy

theorem Route.Follow.line (f : r.Follow A n D) (h : IsComplexManifold R)
    (a : Modules.Invertible A.ideal.asModule) : Modules.Invertible D.ideal.asModule := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    exact invertible_pull i a
  | blow b =>
    obtain ⟨u,rfl⟩ := f
    exact u.invertible h b a
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    exact il v (r.manifold h) (ih u h a)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
