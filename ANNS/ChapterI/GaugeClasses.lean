module

public import ANNS.ChapterI.GaugeAtlas

/-! # The two quotient sets in Mini-Exercise I.7.26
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

/-- Representatives have cover indices in the base universe. Larger covers
can be restricted to one choice of open neighborhood per point. -/
structure Datum where
  Index : Type u
  data : Cocycle Index X G

/-- Actual spaces over X with a G-atlas of local trivializations. -/
structure Presentation where
  Index : Type u
  Total : Type (max u v)
  [topology : TopologicalSpace Total]
  projection : Total → X
  atlas : Atlas Index X Total G F projection

attribute [instance] Presentation.topology

variable [IsTopologicalGroup G]

def gaugeSetoid : Setoid (Datum X G) where
  r a b := GaugeRelated a.data b.data
  iseqv := ⟨fun _ ↦ gauge_refl _,fun h ↦ GaugeRelated.symm h,fun h k ↦ GaugeRelated.trans h k⟩

abbrev DataClasses := Quotient (gaugeSetoid X G)

variable [ContinuousSMul G F] [FaithfulSMul G F]

def isoSetoid : Setoid (Presentation X G F) where
  r a b := a.atlas.Isomorphic b.atlas
  iseqv := by
    constructor
    · exact fun a ↦ (a.atlas.isomorphic_iff a.atlas).mpr (gauge_refl _)
    · intro a b h
      exact b.atlas.isomorphic_of_gauge _ (a.atlas.gauge_of_isomorphic b.atlas h).symm
    · intro a b c h k
      exact a.atlas.isomorphic_of_gauge _ ((a.atlas.gauge_of_isomorphic b.atlas h).trans
        (b.atlas.gauge_of_isomorphic c.atlas k))

abbrev BundleClasses := Quotient (isoSetoid X G F)

variable {X G}

def Datum.bundle (a : Datum X G) : Presentation X G F where
  Index := a.Index
  Total := a.data.TotalSpace (F := F)
  projection := a.data.projection
  atlas := {
    trivialization := a.data.localTrivialization
    cover := a.data.cover
    transition := a.data.transition
    continuousOn_transition := a.data.continuousOn_transition
    transition_formula := fun i j _ hi hj v ↦ a.data.localTrivialization_transition i j hi hj v }

variable {F}

def Presentation.datum (a : Presentation X G F) : Datum X G := ⟨a.Index,a.atlas.cocycle⟩

omit [IsTopologicalGroup G] in
theorem Datum.recover (a : Datum X G) : (a.bundle F).datum = a := rfl

omit [IsTopologicalGroup G] [ContinuousSMul G F] [FaithfulSMul G F] in
theorem Presentation.surjective [Nonempty F] (a : Presentation X G F) : Surjective a.projection := by
  intro x
  obtain ⟨i,hi⟩ := a.atlas.cover x
  exact ⟨_,a.atlas.chartLift_projection i (⟨x,hi⟩,Classical.arbitrary F)⟩

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem Presentation.continuous (a : Presentation X G F) : Continuous a.projection := by
  rw [a.atlas.isQuotientMap_gluingMap.continuous_iff]
  exact continuous_sigma fun i ↦ by
    change Continuous (fun p ↦ a.projection (a.atlas.chartLift i p))
    simp only [a.atlas.chartLift_projection]
    exact continuous_subtypeVal.comp continuous_fst

end ANNS.CousinData
