module

public import ANNS.ChapterIII.LocalCrossingTrim

/-! # ANNS III.2.71–72. Local ambient charts with only the exceptional labels fixed globally -/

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

/-- The coordinates, the ambient manifold and the labels of the original
branches may vary, even on overlaps. Only the marks are globally indexed. -/
structure Piece (E : σ → Set R.space) where
  ambient : LocRingSpC
  idx : Type
  fin : Fintype idx
  walls : idx → Set ambient.space
  good : Boundary walls
  parts : Finset idx
  side : σ ↪ idx
  apart : ∀ j, side j ∉ parts
  enter : unionSpace walls parts ⟶ R
  immersion : LocallyRingedSpace.IsOpenImmersion enter.val
  marks : ∀ j, enter.val.base ⁻¹' E j =
    (embed walls parts).val.base ⁻¹' walls (side j)

attribute [local instance] Piece.immersion Piece.fin

abbrev Piece.obj (a : Piece E) := unionSpace a.walls a.parts
abbrev Piece.region (a : Piece E) := range a.enter.val.base

def Charts (E : σ → Set R.space) : Prop := ∀ x, ∃ a : Piece E, x ∈ a.region

def noMarks (R : LocRingSpC) : Empty → Set R.space := fun _ => ∅

def NC (R : LocRingSpC) : Prop := Charts (noMarks R)

def Bounded (R : LocRingSpC) (k : ℕ) : Prop := ∀ x, Depth.count R x ≤ k

variable (a : Piece E)

theorem Piece.space : IsComplexSpace a.obj := complex a.good a.parts

theorem Piece.reduced : Reduced a.obj := red a.good a.parts

theorem Piece.open_region : IsOpen a.region := a.immersion.base_open.isOpen_range

theorem Piece.number (h : IsComplexSpace R) (p : a.obj.space) :
    Depth.count R (a.enter.val.base p) =
      (here a.walls a.parts ((embed a.walls a.parts).val.base p)).card :=
  (count_open a.enter h a.space p).trans (formula a.good _)

theorem Piece.bound (h : IsComplexSpace R) (hx : x ∈ a.region) :
    Depth.count R x ≤ a.parts.card := by
  obtain ⟨p,rfl⟩ := hx
  rw [a.number h]
  exact Finset.card_le_card (here_subset _ _ _)

theorem Piece.locus (h : IsComplexSpace R) (k : ℕ) :
    a.enter.val.base ⁻¹' atLeast R k = atLeast a.obj k :=
  atLeast_open a.enter h a.space k

theorem Piece.singular :
    a.enter.val.base ⁻¹' singular R = atLeast a.obj 2 :=
  (SingularLocus.preimage_open a.enter).trans (two_eq a.good a.parts).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
