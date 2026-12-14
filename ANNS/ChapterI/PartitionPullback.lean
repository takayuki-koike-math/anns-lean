module

public import Mathlib.Topology.PartitionOfUnity

/-! # Pulling back a partition of unity, for ANNS I.7.34 -/

@[expose] public section
noncomputable section
open Set Function

namespace ANNS.PartitionPullback

variable {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def pullback (ρ : PartitionOfUnity ι X) (f : C(Y,X)) : PartitionOfUnity ι Y where
  toFun i := (ρ i).comp f
  locallyFinite' := ρ.locallyFinite.preimage_continuous f.continuous
  nonneg' i y := ρ.nonneg i (f y)
  sum_eq_one' y _ := ρ.sum_eq_one (mem_univ (f y))
  sum_le_one' y := ρ.sum_le_one (f y)

theorem subordinate (ρ : PartitionOfUnity ι X) (f : C(Y,X))
    {U : ι → Set X} (hρ : ρ.IsSubordinate U) :
    (pullback ρ f).IsSubordinate (fun i ↦ f ⁻¹' U i) := by
  intro i y hy
  apply hρ i
  exact f.continuous.closure_preimage_subset (support (ρ i)) hy

end ANNS.PartitionPullback
