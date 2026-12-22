module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictSteps

/-! # ANNS III.2.71–72. A global order drop on a compact top stratum. -/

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

variable {W₀ : Set A.carrierSpace.space} {X₀ : Set D.carrierSpace.space}
open Monomial.Separation

/-- When the cosupport itself is compact a sequence can be chosen on the
entire space by extending the centers as the empty set outside the chart. -/
theorem MaximalOrder.clear_compact (v : MaximalOrder A.ideal n)
    (h : IsComplexManifold R) (hn : 0 < n) (hc : IsCompact (locus A.ideal n)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      r.Unrestricted ∧ r.Ends A n ∅ := by
  have z := Labelled.empty h
  have t := EquivariantMaximal.adapted equivariant z (fun _ => le_top) hc hn v
  obtain ⟨U,k,hu,a⟩ := z.realize t
  let i := inclusion R U
  have e : locus A.ideal n ⊆ range i.val.base := by rwa [OpenLift.incl_range]
  have u : Clears (A.pull i) n (i.val.base ⁻¹' univ) k := by
    rw [preimage_univ]
    exact a.clears
  obtain ⟨T,π,r,p,f⟩ := Clears.global_iff.mp (u.extend i h e)
  exact ⟨T,π,k,r,p,f⟩

theorem Route.Follow.order_two (f : r.Follow A n D) (h : IsComplexManifold R) (hn : 1 ≤ n) :
    locus D.ideal 2 ⊆ π.val.base ⁻¹' locus A.ideal 2 := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f,A.locus_pull]
  | blow b =>
    obtain ⟨e,rfl⟩ := f
    exact e.order_drop h A.finite b hn
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    exact (il v (r.manifold h)).trans (preimage_mono (ih u h))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
