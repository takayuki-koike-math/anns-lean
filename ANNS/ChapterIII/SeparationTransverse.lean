module

public import ANNS.ChapterIII.SeparationSlice

/-! # ANNS III.2.71–72. Transverse labels inherit coordinates on a reduced closed subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

variable {c : T ⟶ R} {s : σ ↪ ι} (a : Aligned D C (c.val.base y) m r)

def traceLabels (c : T ⟶ R) (D : ι → Set R.space) (s : σ ↪ ι) :
    σ → Set T.space := fun j => c.val.base ⁻¹' D (s j)

theorem slice_origin (b : Form R Z x m r) :
    ∃ z : cut b.domain, z.val = 0 ∧ (insertZero b.domain).val.base z = b.center := by
  have hz : (0 : H m) ∈ cut b.domain := by
    change Slice.incl m r 0 ∈ b.domain
    rw [map_zero,← b.zero]
    exact b.center.property
  let z : cut b.domain := ⟨0,hz⟩
  refine ⟨z,rfl,Subtype.ext ?_⟩
  exact (insert_base b.domain z).trans ((map_zero _).trans b.zero.symm)

theorem trace_slots (hs : ∀ j, s j ∉ C) :
    ∃ t : Monomial.through (traceLabels c D s) y ↪ Fin m,
      ∀ j, a.slot ⟨s j.val,j.property⟩ = (t j).castAdd r := by
  have ht (j : Monomial.through (traceLabels c D s) y) :=
    a.free ⟨s j.val,j.property⟩ (hs j.val)
  choose t he using ht
  have hi : Function.Injective t := by
    intro j k e
    apply Subtype.ext
    apply s.injective
    exact congrArg (fun i : Monomial.through D (c.val.base y) => i.val)
      (a.slot.injective ((he j).trans (by rw [e,he k])))
  exact ⟨⟨t,hi⟩,he⟩

theorem slice_axes (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hs : ∀ j, s j ∉ C)
    (e : ∀ z : a.chart.domain, a.chart.map.val.base z ∈ range c.val.base ↔
      a.chart.map.val.base z ∈ stratum D C) :
    Nonempty (Axes (traceLabels c D s) y) := by
  obtain ⟨f,hf,eq⟩ := slice_chart h hr hc a.chart.immersion
    (fun z => (e z).trans (a.chart.equation z))
  have hb (z : cut a.chart.domain) : c.val.base (f.val.base z) =
      a.chart.map.val.base ((insertZero a.chart.domain).val.base z) := map_comp _ _ eq z
  obtain ⟨z,hz,he⟩ := slice_origin a.chart
  have hy : f.val.base z = y := hc.closed.isEmbedding.injective
    ((hb z).trans ((congrArg a.chart.map.val.base he).trans a.chart.here))
  obtain ⟨t,ht⟩ := trace_slots a hs
  refine ⟨m,cut a.chart.domain,f,hf,z,hz,hy,t,?_⟩
  intro j q
  change c.val.base (f.val.base q) ∈ D (s j) ↔ _
  rw [hb,a.plane]
  apply exists_congr
  intro hj
  rw [ht ⟨j,hj⟩,insert_first]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
