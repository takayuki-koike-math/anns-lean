module

public import ANNS.ChapterIII.MarkedHypersurfaceDropEmbedded

/-! # ANNS III.2.71–72. Finite desingularization with simple total transform for a reduced hypersurface. -/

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

/-- Remark III.2.72 for reduced spaces admitting a hypersurface embedding
of one neighbourhood of the compact singular locus. -/
theorem hypersurface_near_2_72 {c : T ⟶ S}
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (p : singular R ⊆ range π.val.base) (b : ClosedEmbedding.Presentation c)
    (w : Hypersurface S (range c.val.base)) : FiniteResolution R := by
  obtain ⟨G,φ,t⟩ := log_of_hypersurface_near h hr hc π p b w
  exact finite_of_log h hr t

theorem hypersurface_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) (c : R ⟶ S)
    (b : ClosedEmbedding.Presentation c) (w : Hypersurface S (range c.val.base)) :
    FiniteResolution R := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  exact hypersurface_near_2_72 h hr hc (𝟙 R) (fun x _ => ⟨x,rfl⟩) b w

theorem hypersurface_model_2_72 (w : Hypersurface R Z)
    (hc : IsCompact (singular (vanishing R Z).object)) :
    FiniteResolution (vanishing R Z).object := by
  obtain ⟨e,h,hr,_⟩ := Reduction.canonical (example_2_31_i w.1) w.2.1
  apply hypersurface_2_72 h hr hc _ (vanishing R Z).presentation
  rw [DefiningIdeal.inclusion_range,e]
  exact w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
