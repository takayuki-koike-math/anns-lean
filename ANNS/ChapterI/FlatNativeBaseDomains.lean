module

public import ANNS.ChapterI.FlatCocycleVectorBundle

/-! # Actual base domains of the preferred native flat trivializations -/

@[expose] public section
noncomputable section
open Bundle

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [DistribMulAction G F] [SMulCommClass G ℂ F] [ContinuousSMul G F]
    (c : Cocycle ι X G) (hc : c.IsFlat)

theorem native_trivialization_baseSet (x : X) :
    (trivializationAt F (c.NativeFiber (F := F) hc) x).baseSet=c.U (c.cover x).choose :=
  ((c.flatVectorCore hc).baseSet_at _).symm

end ANNS.CousinData.Cocycle
