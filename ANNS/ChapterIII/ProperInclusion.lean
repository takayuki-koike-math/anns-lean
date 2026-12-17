module

public import ANNS.ChapterIII.ComplexSubmanifold
public import ANNS.ChapterIII.ImmersionTests

/-! # ANNS III.2.9. The inclusion in Definition III.2.7 -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

theorem immersion : h.atlas.Immersion A Subtype.val := by
  intro x
  let a := h.frame x
  apply (immersionAt_iff (h.inclusion x) (h.admits a) a.admitted a.here a.mem).mpr
  change Function.Injective (fderiv ℂ (Chart.coord a.inner a.outer Subtype.val) (a.chart x))
  rw [(a.coord_inclusion a.here).fderiv_eq,(incl _ _).hasFDerivAt.fderiv]
  exact Slice.injective _ _

theorem proper_embedding : h.atlas.ProperEmbedding A Subtype.val :=
  ⟨⟨h.immersion,.subtypeVal⟩,h.proper⟩

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
