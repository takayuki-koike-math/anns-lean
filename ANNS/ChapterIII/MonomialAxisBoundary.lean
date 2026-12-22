module

public import ANNS.ChapterIII.MonomialAxisShrink

/-! # ANNS III.2.71–72. Labelled local coordinate hyperplanes and their incidence sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

def through (D : ι → Set R.space) (x : R.space) : Set ι := {i | x ∈ D i}

def faces (D : ι → Set R.space) : Faces ι := Set.range (through D)

def stratum (D : ι → Set R.space) (C : Finset ι) : Set R.space :=
  {x | ∀ i ∈ C, x ∈ D i}

theorem mem_stratum : x ∈ stratum D C ↔ (C : Set ι) ⊆ through D x :=
  ⟨fun h i => h i,fun h _ hi => h hi⟩

/-- The labels are global. Each may have several disjoint pieces. Empty
labels are allowed since a strict transform can disappear in an open set. -/
structure Axes (D : ι → Set R.space) (x : R.space) where
  dim : ℕ
  dom : Opens (H dim)
  map : model dom ⟶ R
  immersion : LocallyRingedSpace.IsOpenImmersion map.val
  p : dom
  zero : p.val = 0
  here : map.val.base p = x
  slot : through D x ↪ Fin dim
  plane : ∀ i (q : dom), map.val.base q ∈ D i ↔
    ∃ h : x ∈ D i, q.val (slot ⟨i,h⟩) = 0

structure Boundary (D : ι → Set R.space) : Prop where
  manifold : IsComplexManifold R
  analytic : ∀ i, AnalyticSubset R (D i)
  charts : ∀ x, Nonempty (Axes D x)

attribute [local instance] Axes.immersion
variable (a : Axes D x)

theorem Axes.on {i : ι} (hi : x ∈ D i) (q : a.dom) :
    a.map.val.base q ∈ D i ↔ q.val (a.slot ⟨i,hi⟩) = 0 := by
  rw [a.plane]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hi,h⟩⟩

theorem Axes.off {i : ι} (hi : x ∉ D i) (q : a.dom) : a.map.val.base q ∉ D i :=
  fun h => hi ((a.plane i q).mp h).choose

theorem Boundary.closed (b : Boundary D) (i : ι) : IsClosed (D i) :=
  analytic_closed (b.analytic i)

theorem Boundary.space (b : Boundary D) : IsComplexSpace R := example_2_31_i b.manifold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
