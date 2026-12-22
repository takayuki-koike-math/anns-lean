module

public import ANNS.ChapterIII.MonomialAdaptedTotal
public import ANNS.ChapterIII.MonomialPullRestriction

/-! # ANNS III.2.71–72. Open restriction and descent of simultaneous center coordinates -/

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

theorem selected_inverse (i : T ⟶ R) (D : ι → Set R.space) (C : Finset ι) :
    selected (inverse i D) C = i.val.base ⁻¹' selected D C := by
  ext y
  rfl

theorem CenterAxes.restrict (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : CenterAxes D Z (i.val.base y) m r) :
    Nonempty (CenterAxes (inverse i D) (i.val.base ⁻¹' Z) y m r) := by
  obtain ⟨B,g,l,q,hg,hq,hc,hu,ht⟩ :=
    overlap_chart a.chart.map i (p := a.chart.center) (y := y) a.chart.here (Equiv.refl _)
  have hs (z : B) : (show a.chart.domain from l.val.base z).val = z.val :=
    funext (ht z)
  have hz : q.val = 0 := (hs q).symm.trans
    ((congrArg Subtype.val hu).trans a.chart.zero)
  have he (z : B) : i.val.base (g.val.base z) = a.chart.map.val.base (l.val.base z) :=
    map_comp _ _ hc z
  have h (z : B) : g.val.base z ∈ i.val.base ⁻¹' Z ↔ Slice.last m r z.val = 0 := by
    rw [mem_preimage,he,a.chart.equation,hs]
  refine ⟨⟨⟨B,g,hg,q,hz,hq,h⟩,a.slot,?_⟩⟩
  intro j z
  change i.val.base (g.val.base z) ∈ D j.val ↔ z.val (a.slot j) = 0
  rw [he,a.plane j,hs]

theorem CenterAxes.image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : CenterAxes (inverse i D) (i.val.base ⁻¹' Z) y m r) :
    Nonempty (CenterAxes D Z (i.val.base y) m r) := by
  refine ⟨⟨⟨_,a.chart.map ≫ i,comp_open _ _,a.chart.center,a.chart.zero,
    congrArg i.val.base a.chart.here,a.chart.equation⟩,a.slot,a.plane⟩⟩

theorem CompatibleCenter.restrict (v : CompatibleCenter D Z)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    CompatibleCenter (inverse i D) (i.val.base ⁻¹' Z) := by
  intro y hy
  obtain ⟨m,n,⟨a⟩⟩ := v (i.val.base y) hy
  exact ⟨m,n,a.restrict i⟩

theorem CompatibleCenter.of_local
    (v : ∀ x ∈ Z, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧
      CompatibleCenter (inverse i D) (i.val.base ⁻¹' Z)) :
    CompatibleCenter D Z := by
  intro x hx
  obtain ⟨T,i,hi,⟨y,rfl⟩,a⟩ := v x hx
  obtain ⟨m,n,⟨b⟩⟩ := a y hx
  exact ⟨m,n,b.image i⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
