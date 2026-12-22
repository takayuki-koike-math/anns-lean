module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictStage

/-! # ANNS III.2.71–72. The canonical reduction of the support commutes with open restrictions. -/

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

theorem carrier_open (A : FiniteIdeal R) (π : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion π.val] :
    ∃ q : (A.pull π).carrierSpace ⟶ A.carrierSpace,
      LocallyRingedSpace.IsOpenImmersion q.val ∧ q ≫ A.embed = (A.pull π).embed ≫ π := by
  have t := open_slice (vanishing R A.ideal.support) π
  rw [IdentityGluing.vanishing_pull,← A.support_pull] at t
  exact t

theorem carrier_iso (A : FiniteIdeal R) (h : IsComplexManifold R)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] (v : Over π ∅) :
    ∃ q : (A.pull π).carrierSpace ⟶ A.carrierSpace,
      q ≫ A.embed = (A.pull π).embed ≫ π ∧ Over q ∅ := by
  obtain ⟨q,hq,u⟩ := carrier_open A π
  have sur : Function.Surjective q.val.base := by
    intro x
    obtain ⟨e,he⟩ := iso_of_empty v
    have t : Function.Surjective π.val.base := by
      rw [← he]
      exact (underlyingHomeo e).surjective
    obtain ⟨y,hy⟩ := t (A.embed.val.base x)
    have p : y ∈ (A.pull π).ideal.support := by
      rw [A.support_pull,mem_preimage,hy]
      exact A.embed_range.le ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := (A.pull π).embed_range.ge p
    refine ⟨z,(vanishing R A.ideal.support).presentation.closed.isEmbedding.injective ?_⟩
    exact (map_comp _ _ u z).trans ((congrArg π.val.base hz).trans hy)
  obtain ⟨e,he⟩ := onto_iso q sur
  refine ⟨q,u,?_⟩
  rw [← he]
  have k := OpenRestriction.manifold π h
  exact iso_over ((A.pull π).carrier_complex k) (A.carrier_complex h)
    ((A.pull π).carrier_reduced k) (A.carrier_reduced h) e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
