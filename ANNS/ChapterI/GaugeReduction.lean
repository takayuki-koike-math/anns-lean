module

public import ANNS.ChapterI.GaugeClassification

/-! # Arbitrarily large atlases reduce to small representatives without changing the class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData

variable {X G ι κ τ α : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  {c : Cocycle ι X G} {d : Cocycle κ X G} {e : Cocycle τ X G}

namespace Cocycle

theorem gauge_refinement (r : c.Refinement κ) : GaugeRelated c r.cocycle := by
  let D : Change c r.cocycle κ := ⟨r.V,r.isOpen_V,r.cover,r.index,id,r.subset,
    fun _ ↦ Subset.rfl,fun _ _ ↦ 1,fun _ ↦ continuousOn_const⟩
  apply gauge_of_change D
  intro a b x _ _
  simp [D,Refinement.cocycle]

variable (c)
def smallRefinement : c.Refinement X where
  V x := c.U (c.cover x).choose
  isOpen_V _ := c.isOpen_U _
  cover x := ⟨x,(c.cover x).choose_spec⟩
  index x := (c.cover x).choose
  subset _ := Subset.rfl

def smallDatum : Datum X G := ⟨X,c.smallRefinement.cocycle⟩

theorem smallDatum_related : GaugeRelated c c.smallDatum.data :=
  gauge_refinement c.smallRefinement

end Cocycle

namespace Atlas

variable {F : Type v} [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F]
  [ContinuousSMul G F] [IsTopologicalGroup G]
  {E : Type*} [TopologicalSpace E] {p : E → X} (A : Atlas ι X E G F p)

/-- No bound on the universe of the original total space or the atlas index. -/
theorem represented :
    A.Isomorphic (A.cocycle.smallDatum.bundle F).atlas :=
  A.isomorphic_of_gauge _ A.cocycle.smallDatum_related

end Atlas

end ANNS.CousinData
