module

public import ANNS.ChapterIII.SliceChart
public import ANNS.ChapterIII.ComplexManifold

/-! # ANNS III.2.7. Closed complex submanifolds, without a purity assumption -/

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

structure IsSubmanifold (A : Atlas X) (S : Set X) : Prop where
  closed : IsClosed S
  local_model : ∀ p : S, ∃ m r, Nonempty (Slice.Frame A p m r)

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

def dim (p : S) := (h.local_model p).choose
def codim (p : S) := (h.local_model p).choose_spec.choose
def frame (p : S) : Slice.Frame A p (h.dim p) (h.codim p) :=
  Classical.choice (h.local_model p).choose_spec.choose_spec

def atlas : Atlas S where
  chart p := (h.frame p).inner
  mem p := (h.frame p).here
  transition p q := (h.frame p).transition (h.frame q)

theorem admits (a : Slice.Frame A p m r) : h.atlas.Admits a.inner :=
  fun z hz ↦ ⟨(h.frame z).transition a (h.frame z).here hz,
    a.transition (h.frame z) hz (h.frame z).here⟩

theorem dimension (p : S) : A.dim p.val = h.atlas.dim p + h.codim p :=
  (h.frame p).dimension

theorem dimension_eq (a : Slice.Frame A p m r) (hu : q ∈ a.chart.source) :
    h.atlas.dim q = m ∧ h.codim q = r := by
  have ht : h.atlas.dim q = m := Atlas.dim_eq (h.admits a) hu
  have hs : A.dim q.val = m+r := Atlas.dim_eq a.admitted (a.in_source hu)
  have hv := h.dimension q
  exact ⟨ht,by omega⟩

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold h.atlas.object := h.atlas.manifold

theorem inclusion : h.atlas.Regular A Subtype.val := fun p ↦
  (coordinates (h.admits (h.frame p)) (h.frame p).admitted
    (h.frame p).here (h.frame p).mem).mpr ((h.frame p).inclusion (h.frame p).here)

include h in
theorem proper : IsProperMap (Subtype.val : S → X) := h.closed.isProperMap_subtypeVal

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
