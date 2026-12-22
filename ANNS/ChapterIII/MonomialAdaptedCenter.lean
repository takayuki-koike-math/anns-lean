module

public import ANNS.ChapterIII.MonomialPanelBoundary

/-! # ANNS III.2.71–72. Smooth centers in simultaneous coordinates with the boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

/-- Coordinates for a smooth center and the boundary at a point on the center.
Both normal and tangential coordinates may be occupied by the boundary. -/
structure CenterAxes (D : ι → Set R.space) (Z : Set R.space)
    (x : R.space) (m r : ℕ) where
  chart : Form R Z x m r
  slot : through D x ↪ Fin (m+r)
  plane : ∀ i : through D x, ∀ q : chart.domain, chart.map.val.base q ∈ D i.val ↔
    q.val (slot i) = 0

def CompatibleCenter (D : ι → Set R.space) (Z : Set R.space) : Prop :=
  ∀ x ∈ Z, ∃ m n, Nonempty (CenterAxes D Z x m (n+1))

theorem Boundary.stratum_center (h : Boundary D) (hc : C.Nonempty) :
    CompatibleCenter D (stratum D C) := by
  intro x hx
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hc))
  obtain ⟨m,⟨b⟩⟩ := h.align hx hn
  exact ⟨m,n,⟨⟨b.chart,b.slot,fun i => b.on i.property⟩⟩⟩

def after (π : T ⟶ R) (D : ι → Set R.space) (Z : Set R.space) : Option ι → Set T.space
  | none => π.val.base ⁻¹' Z
  | some i => strict π Z (D i)

theorem after_stratum (π : T ⟶ R) (D : ι → Set R.space) (C : Finset ι) :
    after π D (stratum D C) = upstairs π D C := by
  funext j
  cases j <;> rfl

theorem Boundary.after_closed (_h : Boundary D) (π : T ⟶ R) (hz : IsClosed Z) :
    ∀ j, IsClosed (after π D Z j)
  | none => hz.preimage π.val.base.hom.continuous
  | some _ => isClosed_closure

theorem Boundary.after_old (h : Boundary D) (hi : y ∈ after π D Z (some i)) :
    π.val.base y ∈ D i :=
  strict_subset π _ (h.closed i) hi

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
