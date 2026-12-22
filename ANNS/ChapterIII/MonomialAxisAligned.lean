module

public import ANNS.ChapterIII.MonomialAxisBlocks

/-! # ANNS III.2.71–72. Charts adapted to an intersection without losing the other labels -/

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

attribute [local instance] Axes.immersion

structure Aligned (D : ι → Set R.space) (C : Finset ι) (x : R.space) (m r : ℕ) where
  center : x ∈ stratum D C
  chart : Form R (stratum D C) x m r
  slot : through D x ↪ Fin (m+r)
  index : C ≃ Fin r
  last : ∀ i : C, slot ⟨i.val,center i.val i.property⟩ = Fin.natAdd m (index i)
  plane : ∀ i (q : chart.domain), chart.map.val.base q ∈ D i ↔
    ∃ h : x ∈ D i, q.val (slot ⟨i,h⟩) = 0

variable (a : Aligned D C x m r)

theorem Aligned.on {i : ι} (hi : x ∈ D i) (q : a.chart.domain) :
    a.chart.map.val.base q ∈ D i ↔ q.val (a.slot ⟨i,hi⟩) = 0 := by
  rw [a.plane]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hi,h⟩⟩

theorem Aligned.off {i : ι} (hi : x ∉ D i) (q : a.chart.domain) :
    a.chart.map.val.base q ∉ D i := fun h => hi ((a.plane i q).mp h).choose

theorem Aligned.chosen (i : C) (q : a.chart.domain) :
    a.chart.map.val.base q ∈ D i.val ↔ q.val (Fin.natAdd m (a.index i)) = 0 := by
  rw [a.on (a.center _ i.property),a.last]

theorem Aligned.free (i : through D x) (hi : i.val ∉ C) :
    ∃ j : Fin m, a.slot i = j.castAdd r := by
  apply first_block
  intro j h
  let k := a.index.symm j
  have he : a.slot i = a.slot ⟨k.val,a.center k.val k.property⟩ := by
    rw [a.last]
    simpa only [k,a.index.apply_symm_apply] using h
  exact hi ((congrArg Subtype.val (a.slot.injective he)).symm ▸ k.property)

theorem Aligned.tied (i : through D x) (hi : i.val ∈ C) :
    a.slot i = Fin.natAdd m (a.index ⟨i.val,hi⟩) := a.last ⟨i.val,hi⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
