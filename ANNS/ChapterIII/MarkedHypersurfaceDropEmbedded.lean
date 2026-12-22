module

public import ANNS.ChapterIII.MarkedHypersurfaceDropSingular

/-! # ANNS III.2.71–72. It suffices that a neighbourhood of the compact singular set embeds as a hypersurface. -/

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

theorem log_of_hypersurface_near {c : T ⟶ S}
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (p : singular R ⊆ range π.val.base) (b : ClosedEmbedding.Presentation c)
    (w : Hypersurface S (range c.val.base)) :
    ∃ (G : LocRingSpC) (φ : G ⟶ R), LogResolution (singularIdeal R) φ := by
  let A : FiniteIdeal S := ⟨vanishing S (range c.val.base),
    finite_vanishing (example_2_31_i w.1) w.2.1⟩
  have r : A.ideal.support = range c.val.base := support_vanishing w.2.1
  have z : Hypersurface S A.ideal.support := by rw [r]; exact w
  have v : vanishing S A.ideal.support = A.ideal := by rw [r]
  obtain ⟨e,_,_⟩ := Monomial.Separation.closed_equiv (space_out π h)
    (ReducedFunctions.reduced_open π hr) (A.carrier_complex w.1) (A.carrier_reduced w.1)
    b (vanishing S A.ideal.support).presentation (A.embed_range.trans r).symm
  let _ := iso_open e.symm
  let j := e.inv ≫ π
  let _ : LocallyRingedSpace.IsOpenImmersion j.val := comp_open e.symm.hom π
  have s : singular R ⊆ range j.val.base := by
    intro x hx
    obtain ⟨y,rfl⟩ := p hx
    obtain ⟨y',hy'⟩ := (underlyingHomeo e.symm).surjective y
    exact ⟨y',congrArg π.val.base hy'⟩
  obtain ⟨L,q,n,g,t⟩ := FiniteIdeal.smooth_steps z v (compact_singular j s hc)
  exact resolve_singular_near j h hr s hc g t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
