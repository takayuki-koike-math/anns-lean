module

public import ANNS.ChapterIII.StrictSubspaceImage

/-! # ANNS III.2.71–72. Properness and density on the strict transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}
variable {c : S ⟶ R} {b : L ⟶ T} {q : L ⟶ S}

theorem proper_cancel (q : L ⟶ S) (c : S ⟶ R) (hc : Function.Injective c.val.base)
    (h : IsProperMap (q ≫ c).val.base) : IsProperMap q.val.base := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨q.val.base.hom.continuous,?_,?_⟩
  · intro F hf
    have e : c.val.base ⁻¹' ((q ≫ c).val.base '' F) = q.val.base '' F := by
      change c.val.base ⁻¹' ((c.val.base ∘ q.val.base) '' F) = _
      rw [Set.image_comp,Set.preimage_image_eq _ hc]
    rw [← e]
    exact (h.isClosedMap _ hf).preimage c.val.base.hom.continuous
  intro z
  have e : (q ≫ c).val.base ⁻¹' {c.val.base z} = q.val.base ⁻¹' {z} := by
    ext p
    exact hc.eq_iff
  rw [← e]
  exact h.isCompact_preimage isCompact_singleton

theorem proper_on (hc : ClosedEmbedding.Presentation c) (hb : ClosedEmbedding.Presentation b)
    (e : q ≫ c = b ≫ π) (hp : IsProperMap π.val.base) : IsProperMap q.val.base := by
  apply proper_cancel q c hc.closed.injective
  rw [e]
  exact hp.comp hb.closed.isProperMap

theorem strict_dense (hb : ClosedEmbedding.Presentation b)
    (e : range b.val.base = strict π E W) :
    Dense (b.val.base ⁻¹' π.val.base ⁻¹' Eᶜ) := by
  have he : π.val.base ⁻¹' (W \ E) ⊆ b.val.base '' (b.val.base ⁻¹' π.val.base ⁻¹' Eᶜ) := by
    intro y hy
    obtain ⟨p,rfl⟩ := e.ge (subset_closure hy)
    exact ⟨p,hy.2,rfl⟩
  intro p
  rw [hb.closed.isEmbedding.closure_eq_preimage_closure_image]
  exact closure_mono he (e.le ⟨p,rfl⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
