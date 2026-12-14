module

public import ANNS.ChapterI.GaugeClasses

/-! # ANNS Mini-Exercise I.7.26 — classification of topological G-bundles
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

variable (X : Type u) [TopologicalSpace X] (G : Type w) [Group G] [TopologicalSpace G]
  (F : Type v) [TopologicalSpace F] [MulAction G F]
  [IsTopologicalGroup G] [ContinuousSMul G F] [FaithfulSMul G F]

def extract : BundleClasses X G F → DataClasses X G :=
  Quotient.map Presentation.datum (fun a b h ↦ a.atlas.gauge_of_isomorphic b.atlas h)

def realize : DataClasses X G → BundleClasses X G F :=
  Quotient.map (Datum.bundle F) (fun a b h ↦
    (a.bundle F).atlas.isomorphic_of_gauge (b.bundle F).atlas h)

/-- Appendix pp.843–844. The forward map extracts transition functions.
The inverse glues the actual total space with the prescribed local trivializations. -/
def mini_exercise_7_26 : BundleClasses X G F ≃ DataClasses X G where
  toFun := extract X G F
  invFun := realize X G F
  left_inv := by
    intro a
    refine Quotient.inductionOn a ?_
    intro A
    exact Quotient.sound ((A.datum.bundle F).atlas.isomorphic_of_gauge A.atlas
      (gauge_refl A.atlas.cocycle))
  right_inv := by
    intro a
    refine Quotient.inductionOn a (fun _ ↦ rfl)

theorem mini_exercise_7_26_apply (A : Presentation X G F) :
    mini_exercise_7_26 X G F (Quotient.mk (isoSetoid X G F) A) =
      Quotient.mk (gaugeSetoid X G) A.datum := rfl

theorem mini_exercise_7_26_symm_apply (a : Datum X G) :
    (mini_exercise_7_26 X G F).symm (Quotient.mk (gaugeSetoid X G) a) =
      Quotient.mk (isoSetoid X G F) (a.bundle F) := rfl

end ANNS.CousinData
