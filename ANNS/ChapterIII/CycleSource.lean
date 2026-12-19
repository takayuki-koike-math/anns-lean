module

public import ANNS.ChapterIII.ExceptionalNull
public import ANNS.ChapterIII.IsolatedDimension

/-! # ANNS III.2.96. A proper smooth source over the reduced analytic subset. The general existence input is isolated here. -/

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

abbrev subspace (R : LocRingSpC) (A : Set R.space) := (vanishing R A).object

/-- The only resolution data used for integration. The proper map is an isomorphism
over the regular locus, and no component is contained in its complement. -/
structure Source (R : LocRingSpC) (A : Set R.space) where
  domain : LocRingSpC
  map : domain ⟶ subspace R A
  smooth : IsComplexManifold domain
  modification : Over map (singular (subspace R A))

theorem source_of_resolution (input : DesingularizationInput)
    (h : IsComplexSpace R) (ha : AnalyticSubset R A) : Nonempty (Source R A) := by
  obtain ⟨_,hs,hr,_⟩ := canonical h ha
  obtain ⟨T,f,g,a,_⟩ := remark_2_72 input hs hr
  exact ⟨T,f,g,a⟩

def smooth_source (hs : IsComplexManifold (subspace R A)) : Source R A where
  domain := subspace R A
  map := 𝟙 _
  smooth := hs
  modification := by
    rw [smooth_singular hs]
    exact identity_over (example_2_31_i hs) (Components.manifold_reduced hs)

theorem smooth_zero (h : IsComplexSpace R) (hr : Reduced R)
    (hp : ∀ z, localDim R z = 0) : IsComplexManifold R := by
  apply (manifold_iff_nonSingular h).mpr
  intro x
  have hd : Dense (regular R) := by simpa [singular_eq] using dense_outside h hr
  obtain ⟨y,hy,he⟩ := hd.inter_open_nonempty _ ((zero_iff_isolated h x).mp (hp x))
    (singleton_nonempty _)
  exact (mem_singleton_iff.mp hy) ▸ he

def zero_source (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hp : ∀ z, localDim (subspace R A) z = 0) : Source R A :=
  smooth_source (smooth_zero (canonical h ha).2.1 (canonical h ha).2.2.1 hp)

namespace Source

variable (s : Source R A)

abbrev arrow : s.domain ⟶ R := s.map ≫ (vanishing R A).inclusionMap

def project : s.domain.space → R.space := s.arrow.val.base

theorem project_apply (z : s.domain.space) :
    s.project z = (vanishing R A).j (s.map.val.base z) := rfl

theorem proper : IsProperMap s.project :=
  (vanishing R A).inclusion_closed.isProperMap.comp s.modification.proper

theorem regular_map (h : IsComplexManifold R) :
    s.smooth.chart.atlas.Regular h.chart.atlas s.project :=
  Modeled.hol_base s.smooth.chart h.chart s.arrow

theorem pure (hp : ∀ z,localDim (subspace R A) z = p) : s.smooth.chart.atlas.Pure p :=
  (pure_iff s.smooth.chart).mp (pure_upstairs s.modification s.smooth hp)

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
