module

public import ANNS.ChapterIII.MaximalRegularClosure

/-! # ANNS III.2.45. The canonical index by the distinct components of the regular locus -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem family_range (h : IsComplexSpace R) : range (family R) = components R univ := by
  ext Z
  rw [component_iff h]
  constructor
  · rintro ⟨⟨_,x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨⟨_,x,hx,rfl⟩,rfl⟩

theorem family_mem (h : IsComplexSpace R) (i : pieces R) : family R i ∈ components R univ :=
  (family_range h).le (mem_range_self i)

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
