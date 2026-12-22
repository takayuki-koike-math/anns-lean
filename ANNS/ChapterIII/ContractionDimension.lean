module

public import ANNS.ChapterIII.ContractionCompact
public import ANNS.ChapterIII.IsolatedDimension

/-! # ANNS III.2.183. Positive Krull dimension for compact reduced subspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {f : R ⟶ T} (h : IsComplexSpace R)
open Filter
open scoped Topology
variable {Z A : Set R.space}
variable (p : IsContraction f)

include h in
/-- A compact analytic subset has positive dimension precisely when it is infinite.
    This also handles the empty set, whose ANNS dimension is bottom. -/
theorem positive_iff_infinite (a : AnalyticSubset R Z) (k : IsCompact Z) :
    0 < Dimension.dim (vanishing R Z).object ↔ Z.Infinite := by
  let := h.hausdorff
  let J := vanishing R Z
  have s : J.support = Z := support_vanishing a
  have b : IsComplexSpace J.object := (Reduction.canonical h a).2.1
  constructor
  · intro w t
    have e : J.support.Finite := s.symm ▸ t
    have d : DiscreteTopology J.object.space :=
      isDiscrete_iff_discreteTopology.mp e.isDiscrete
    apply (not_lt_of_ge _ w)
    apply iSup_le
    intro z
    exact ((Dimension.zero_iff_isolated b z).mpr
      (discreteTopology_iff_isOpen_singleton.mp d z)).le
  · intro t
    by_contra! u
    have d : DiscreteTopology J.object.space := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro z
      exact (Dimension.zero_iff_isolated b z).mp
        (le_antisymm ((Dimension.local_le J.object z).trans u) (Dimension.nonneg J.object z))
    have i : _root_.IsDiscrete J.support := isDiscrete_iff_discreteTopology.mpr d
    exact t (k.finite (s ▸ i))

include h in
theorem compact_positive (i : IsReduction f) (a : AnalyticSubset R Z) (c : IsCompact Z)
    (u : Components.Irreducible R Z) (v : 0 < Dimension.dim (vanishing R Z).object) :
    Z ⊆ exceptional f :=
  contracted h i a c u ((positive_iff_infinite h a c).mp v)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
