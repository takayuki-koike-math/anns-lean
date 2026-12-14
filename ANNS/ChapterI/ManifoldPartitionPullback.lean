module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Pulling an actual smooth partition of unity back by a smooth map -/

@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldPartitionPullback

variable {ι E E' H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    (P : SmoothPartitionOfUnity ι I M univ) (f : C^∞⟮J,N;I,M⟯)

def pullback : SmoothPartitionOfUnity ι J N univ where
  toFun i := (P i).comp f
  locallyFinite' := P.locallyFinite.preimage_continuous f.property.continuous
  nonneg' i x := P.nonneg i (f x)
  sum_eq_one' x _ := P.sum_eq_one (mem_univ (f x))
  sum_le_one' x := P.sum_le_one (f x)

theorem pullback_apply (i : ι) (x : N) : pullback P f i x=P i (f x) := rfl

theorem pullback_tsupport (i : ι) : tsupport (pullback P f i) ⊆ f ⁻¹' tsupport (P i) := by
  apply closure_minimal
  · intro x hx
    exact subset_closure hx
  · exact isClosed_closure.preimage f.property.continuous

end ANNS.ManifoldPartitionPullback
