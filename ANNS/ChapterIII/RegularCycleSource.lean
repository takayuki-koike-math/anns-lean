module

public import ANNS.ChapterIII.CycleSource

/-! # ANNS III.2.96. The source of integration off the exceptional set maps one-to-one onto the actual regular locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source

variable (s : Source R A)

theorem image (ha : AnalyticSubset R A) : Set.range s.project = A := by
  have e : s.project = (vanishing R A).j ∘ s.map.val.base := rfl
  rw [e,Set.range_comp,s.modification.onto.range_eq,Set.image_univ]
  exact (vanishing R A).inclusion_range.trans (support_vanishing ha)

abbrev good := above s.map s.modification.analytic

theorem good_image : s.project '' (s.good : Set s.domain.space) = regularPart R A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨s.map.val.base y,not_not.mp hy,rfl⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨y,rfl⟩ := s.modification.onto z
  exact ⟨y,not_not.mpr hz,rfl⟩

theorem good_iff {z : s.domain.space} : z ∈ s.good ↔ s.project z ∈ regularPart R A := by
  constructor
  · intro hz
    exact s.good_image.le (mem_image_of_mem _ hz)
  rintro ⟨y,hy,he⟩
  have h : y = s.map.val.base z := Subtype.ext he
  exact not_not.mpr (h ▸ hy)

theorem good_embedding :
    Topology.IsEmbedding (fun z : s.good ↦ s.project z.val) :=
  (vanishing R A).inclusion_closed.isEmbedding.comp s.modification.open_comp.base_open.isEmbedding

def regularHomeo : s.good ≃ₜ regularPart R A :=
  s.good_embedding.toHomeomorph.trans (Homeomorph.setCongr
    ((image_eq_range _ _).symm.trans s.good_image))

theorem regularHomeo_apply (z : s.good) :
    (s.regularHomeo z).val = s.project z.val := rfl

theorem regular_iso :
    ∃ e : s.domain.restrict s.good ≅ (subspace R A).restrict (outside s.modification.analytic),
      e.hom ≫ inclusion _ _ = inclusion _ _ ≫ s.map := s.modification.off

theorem regular_ae (k : s.smooth.chart.atlas.Pure p) (y : s.domain.space)
    (μ : MeasureTheory.Measure (H p)) [μ.IsAddHaarMeasure] :
    ∀ᵐ z ∂μ,z ∈ (k.coord y).target → (k.coord y).symm z ∈ s.good :=
  exceptional_ae_pure s.modification s.smooth k y μ

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
