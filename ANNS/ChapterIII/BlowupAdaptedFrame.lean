module

public import ANNS.ChapterIII.BlowupGluingExistence
public import ANNS.ChapterIII.AdjunctionImmersion

/-! # ANNS III.2.71–72. Adapted coordinates from the intrinsic smoothness of the center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted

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
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

/-- The smoothness condition used in a resolution step concerns the
quotient space, without an ambient coordinate assumption. -/
theorem modeled (hz : Smooth R Z) : Modeled (vanishing R Z).object := by
  intro p
  have hx : p.val ∈ Z := by
    exact Set.mem_of_subset_of_mem (support_vanishing hz.1).le p.property
  obtain ⟨m,hm⟩ := hz.2 p.val hx
  exact ⟨m,(SmoothLocus.at_iff p).mp hm⟩

theorem immersion (h : IsComplexManifold R) (k : Modeled I.object) :
    k.atlas.Embedding h.chart.atlas I.inclusionMap.val.base := by
  refine ⟨?_,I.inclusion_closed.isEmbedding⟩
  let a := k.identification.hom
  let b := h.chart.identification.inv
  let _ : LocallyRingedSpace.IsOpenImmersion a.val := iso_open k.identification
  let _ : LocallyRingedSpace.IsOpenImmersion b.val := iso_open h.chart.identification.symm
  apply Adjunction.immersion_of_stalks (A := h.chart.atlas) (B := k.atlas)
    (a ≫ I.inclusionMap ≫ b)
  intro p
  rw [Pullback.sharp_comp,Pullback.sharp_comp]
  exact (openStalk a p).surjective.comp
    ((show Function.Surjective (Pullback.sharp I.inclusionMap (a.val.base p)) from
      I.germRestrict_surjective _).comp (openStalk b _).surjective)

theorem frame (h : IsComplexManifold R) (hz : Smooth R Z) (x : Z) :
    ∃ m r, Nonempty (Slice.Frame h.chart.atlas x m r) := by
  have he := immersion h (modeled hz)
  have hs : range (vanishing R Z).inclusionMap.val.base = Z :=
    (vanishing R Z).inclusion_range.trans (support_vanishing hz.1)
  have ht : IsSubmanifold h.chart.atlas Z := by
    rw [← hs]
    exact definition_2_7.mpr ⟨(vanishing R Z).inclusion_closed.isClosed_range,he.equations⟩
  exact ⟨_,_,⟨ht.frame x⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted
