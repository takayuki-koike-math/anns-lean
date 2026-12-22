module

public import ANNS.ChapterIII.CycleSource

/-! # ANNS III.2.96. The canonical parameter manifold of the regular locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}

/-- An intrinsic manifold of integration with its holomorphic inclusion.
No smooth compactification or modification is part of these data. -/
structure Param (R : LocRingSpC) (A : Set R.space) where
  domain : LocRingSpC
  arrow : domain ⟶ R
  smooth : IsComplexManifold domain
  embedding : Topology.IsEmbedding arrow.val.base
  image : Set.range arrow.val.base = regularPart R A

/-- The regular part as an open subspace of the reduced analytic subset. -/
def locus (R : LocRingSpC) (A : Set R.space) : Opens (subspace R A).space :=
  ⟨regular (subspace R A), regular_open _⟩

theorem smooth_locus (h : IsComplexSpace R) (ha : AnalyticSubset R A) :
    IsComplexManifold ((subspace R A).restrict (locus R A)) := by
  have he := (canonical h ha).2.1
  let := he.hausdorff
  let := he.countable
  refine ⟨inferInstanceAs (T2Space (locus R A)),
    inferInstanceAs (SecondCountableTopology (locus R A)), ?_⟩
  intro z
  obtain ⟨n,hn⟩ := (show NonSingularAt (subspace R A) z.val from z.property)
  exact ⟨n,ModeledAt.of_open (inclusion (subspace R A) (locus R A)) hn⟩

def regularParam (h : IsComplexSpace R) (ha : AnalyticSubset R A) : Param R A where
  domain := (subspace R A).restrict (locus R A)
  arrow := inclusion _ _ ≫ (vanishing R A).inclusionMap
  smooth := smooth_locus h ha
  embedding := (vanishing R A).inclusion_closed.isEmbedding.comp
    (show Topology.IsEmbedding (Subtype.val : locus R A → (subspace R A).space)
      from Topology.IsEmbedding.subtypeVal)
  image := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩

theorem regular_pure (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z = p) :
    (regularParam h ha).smooth.chart.atlas.Pure p := by
  apply (pure_iff (regularParam h ha).smooth.chart).mp
  intro z
  apply (smooth_iff (regularParam h ha).smooth.chart z).mp
  exact (Dimension.open_eq (inclusion _ (locus R A)) z).symm.trans (hp _)

namespace Param

variable (s : Param R A)

def project : s.domain.space → R.space := s.arrow.val.base

theorem continuous : Continuous s.project := s.embedding.continuous

theorem inj : Function.Injective s.project := s.embedding.injective

theorem mem (x : s.domain.space) : s.project x ∈ regularPart R A :=
  s.image.le ⟨x,rfl⟩

theorem mem_set (ha : AnalyticSubset R A) (x : s.domain.space) : s.project x ∈ A := by
  obtain ⟨z,_,he⟩ := s.mem x
  exact ((vanishing R A).inclusion_range.trans (support_vanishing ha)).le ⟨z,he⟩

theorem regular_map (h : IsComplexManifold R) :
    s.smooth.chart.atlas.Regular h.chart.atlas s.project :=
  Modeled.hol_base s.smooth.chart h.chart s.arrow

end Param

end ANNS.ChapterIII.RegularIntegration

