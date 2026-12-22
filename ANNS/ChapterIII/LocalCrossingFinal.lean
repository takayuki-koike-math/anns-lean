module

public import ANNS.ChapterIII.LocalCrossingImage

/-! # ANNS III.2.71–72. Global SNC at depth one without global labels for the initial branches -/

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

theorem axes_image (c : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion c.val]
    (g : Boundary (Monomial.inverse c E)) (y : T.space) :
    Nonempty (Axes E (c.val.base y)) := by
  obtain ⟨u⟩ := g.charts y
  exact ⟨u.dim,u.dom,u.map ≫ c,comp_open _ _,u.p,u.zero,
    congrArg c.val.base u.here,u.slot,u.plane⟩

theorem Piece.final (k : IsComplexManifold R) :
    Boundary (Monomial.inverse a.enter E) := by
  have he : Monomial.inverse a.enter E =
      traceLabels (embed a.walls a.parts) a.walls a.side := funext a.marks
  rw [he]
  exact trace_union a.good a.space a.reduced (defining a.walls a.parts).presentation
    (embed_range a.good a.parts) a.apart
    (no_seam a.good (OpenRestriction.manifold a.enter k))

theorem Charts.boundary (g : Charts E) (k : IsComplexManifold R) : Boundary E := by
  refine of_axes k fun x => ?_
  obtain ⟨a,p,rfl⟩ := g x
  exact axes_image a.enter (a.final k) p

theorem tracked_final [Fintype σ] (k : IsComplexManifold R) (E : σ → Set R.space) :
    tracked E = selected E Finset.univ := by
  rw [tracked,smooth_singular k,empty_union]
  ext z
  exact ⟨fun ⟨i,hi⟩ => ⟨i,Finset.mem_univ _,hi⟩,fun ⟨i,_,hi⟩ => ⟨i,hi⟩⟩

theorem Charts.last [Fintype σ] (g : Charts E) (h : IsComplexSpace R)
    (b : Bounded R 1) : IsComplexManifold R ∧ Labelled R (tracked E) := by
  have k := g.manifold h b
  exact ⟨k,σ,inferInstance,E,g.boundary k,tracked_final k E⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
