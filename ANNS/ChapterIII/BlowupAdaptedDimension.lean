module

public import ANNS.ChapterIII.BlowupAdaptedForm

/-! # ANNS III.2.71–72. The free coordinates and the defining coordinates have the intrinsic dimensions -/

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

open AnalyticGeometry.Codimension Crossings

attribute [local instance] Form.immersion

theorem Form.dimension (a : Form R Z x m r) : ModeledAt R x (m+r) := by
  have he := (model_pure a.domain a.center).open_image a.map
  rw [a.here] at he
  exact he

theorem prescribed (h : IsComplexManifold R) (hz : Smooth R Z)
    (hm : SmoothLocus.At R Z x m) :
    ∃ r, Nonempty (Form R Z x m r) := by
  let k := modeled hz
  obtain ⟨p,rfl,hp⟩ := hm
  obtain ⟨r,hr,he⟩ := (immersion h k).equations_at p
  obtain ⟨d,hd,⟨b⟩⟩ := he.frame
  have hdim : k.atlas.dim p = m := (k.at_dimension p).unique hp
  have eq : d+r = r+k.atlas.dim p := hd.symm.trans hr
  have e : d = m := by omega
  subst d
  let a := ofFrame h b
  have hs : range (vanishing R Z).inclusionMap.val.base = Z :=
    (vanishing R Z).inclusion_range.trans (support_vanishing hz.1)
  exact ⟨r,⟨a.domain,a.map,a.immersion,a.center,a.zero,a.here,
    fun q => (Set.ext_iff.mp hs _).symm.trans (a.equation q)⟩⟩

theorem codimension (h : IsComplexManifold R) (hz : Smooth R Z)
    (hm : SmoothLocus.At R Z x m) :
    Nonempty (Form R Z x m (Codimension.atPoint R Z x)) := by
  obtain ⟨r,⟨a⟩⟩ := prescribed h hz hm
  rw [Codimension.atPoint_eq (Dimension.smooth a.dimension) hm.dimension]
  simpa using (show Nonempty (Form R Z x m r) from ⟨a⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted
