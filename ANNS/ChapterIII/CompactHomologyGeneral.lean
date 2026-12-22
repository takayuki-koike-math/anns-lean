module

public import ANNS.ChapterIII.HomologyLocalToGlobal
public import ANNS.ChapterIII.AnalyticNeighborhood

/-! # III.2.56. Integral homology of a compact analytic subset -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.AlgebraicTopology
variable {R : LocRingSpC} {A : Set R.space}

/-- III.2.57 gives local contractibility via a retraction of a small ambient ball
into the prescribed neighborhood. The ball need only meet the analytic set in
a neighborhood whose inclusion is nullhomotopic. -/
theorem locally_contractible_space (h : IsComplexSpace R) : LocallyContractibleSpace R.space :=
  Descent.locally_contractible h

theorem locally_contractible_subset (h : IsComplexSpace R) (ha : AnalyticSubset R A) :
    LocallyContractibleSpace ↥A := by
  have h' := locally_contractible_space (Reduction.canonical h ha).2.1
  change LocallyContractibleSpace ↥(vanishing R A).support at h'
  rwa [support_vanishing ha] at h'

/-- The integral singular homology of any compact complex space is
finitely generated in every degree. -/
theorem finite_homology_space (h : IsComplexSpace R) [CompactSpace R.space] (q : ℕ) :
    Module.Finite ℤ (IntegralSingularHomology R.space q) := by
  let := h.hausdorff
  exact FiniteHomology.locally_contractible (locally_contractible_space h) q

/-- The homology assertion of III.2.56. No assumption on smoothness, pure
dimension, reduction, triangulations, or good covers. -/
theorem compact_homology_2_56 (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) :
    Module.Finite ℤ (IntegralSingularHomology A q) := by
  let := h.hausdorff
  let := isCompact_iff_compactSpace.mp hc
  exact FiniteHomology.locally_contractible (locally_contractible_subset h ha) q

/-- The ambient hypotheses of the earlier application `compact_homology`
suffice without a triangulation theorem or a pure dimension. -/
theorem compact_homology_manifold (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) :
    Module.Finite ℤ (IntegralSingularHomology A q) :=
  compact_homology_2_56 (example_2_31_i h) ha hc q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
