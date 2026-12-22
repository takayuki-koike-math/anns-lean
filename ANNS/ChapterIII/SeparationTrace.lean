module

public import ANNS.ChapterIII.SeparationTransverse

/-! # ANNS III.2.71–72. Induced SNC families on intersections and disjoint unions -/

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

theorem from_axes {F : σ → Set T.space} (h : IsComplexSpace T)
    (t : ∀ y, Nonempty (Axes F y)) : Boundary F := by
  refine of_axes ⟨h.hausdorff,h.countable,fun y => ?_⟩ t
  obtain ⟨b⟩ := t y
  have hd := (model_pure b.dom b.p).open_image b.map
  rw [b.here] at hd
  exact ⟨_,hd⟩

theorem trace_stratum (b : Boundary D) (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (he : range c.val.base = stratum D C)
    (hs : ∀ j, s j ∉ C) : Boundary (traceLabels c D s) := by
  apply from_axes h
  intro y
  obtain ⟨m,⟨a⟩⟩ := b.align (he.le (mem_range_self y)) rfl
  exact slice_axes a h hr hc hs (fun _ => by rw [he])

theorem in_slice (a : Aligned D {i} x m 1) (hi : i ∈ A) (hn : x ∉ seam D A)
    (z : a.chart.domain) :
    a.chart.map.val.base z ∈ selected D A ↔ a.chart.map.val.base z ∈ stratum D {i} := by
  have hx := a.center i (Finset.mem_singleton_self _)
  constructor
  · rintro ⟨j,hj,hz⟩ k hk
    have hj' : x ∈ D j := ((a.plane j z).mp hz).choose
    have hji : i = j := by_contra fun h => hn ⟨i,hi,j,hj,h,hx,hj'⟩
    rwa [(Finset.mem_singleton.mp hk).trans hji]
  exact fun hz => ⟨i,hi,hz _ (Finset.mem_singleton_self _)⟩

theorem trace_union (b : Boundary D) (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (he : range c.val.base = selected D A)
    (hs : ∀ j, s j ∉ A) (hn : seam D A = ∅) : Boundary (traceLabels c D s) := by
  apply from_axes h
  intro y
  obtain ⟨i,hi,hx⟩ := he.le (mem_range_self y)
  have ht : c.val.base y ∈ stratum D {i} := by simpa [stratum] using hx
  obtain ⟨m,⟨a⟩⟩ := b.align ht (Finset.card_singleton i)
  refine slice_axes a h hr hc (fun j hj => hs j ((Finset.mem_singleton.mp hj).symm ▸ hi)) ?_
  intro z
  rw [he]
  exact in_slice a hi (by rw [hn]; simp) z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
