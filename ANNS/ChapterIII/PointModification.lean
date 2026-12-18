module

public import ANNS.ChapterIII.ProperModification
public import ANNS.ChapterIII.SmoothOpenAtlas
public import ANNS.ChapterIII.PointCoherence
public import ANNS.ChapterIII.ManifoldBlowup
public import ANNS.ChapterIII.BlowupDense
public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS III.2.69. A point blow-up in any positive dimension is a proper modification. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas PointBlowup SmoothLocus

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} (c : Center M p n)

theorem point_away [T1Space X] : Away c.morphism {p} := by
  let i := atlasInclusion c.atlas c.offCenter
  let j := atlasInclusion M (Center.puncture p)
  refine ⟨_,i,atlasInclusion_open _ _,?_,?_⟩
  · ext z
    exact ⟨fun ⟨q,hq⟩ ↦ hq ▸ (show c.morphism.val.base (i.val.base q) ≠ p from q.property),
      fun h ↦ ⟨⟨z,h⟩,rfl⟩⟩
  have eq : i ≫ c.morphism = c.offIso.toIso.hom ≫ j := by
    apply Functions.morphism_ext
    rfl
  rw [eq]
  have := iso_open c.offIso.toIso
  exact comp_open _ _

theorem point_over [T2Space X] [SecondCountableTopology X] :
    Over c.morphism {p} :=
  ⟨example_2_31_i c.manifold,example_2_31_i M.manifold,
    Components.manifold_reduced c.manifold,Components.manifold_reduced M.manifold,
    c.proper,c.onto,(AnalyticGeometry.atlas_iff M).mpr (M.analytic_singleton p),c.dense,
    point_away c⟩

theorem point [T2Space X] [SecondCountableTopology X] :
    ProperModification c.morphism := ⟨_,point_over c⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
