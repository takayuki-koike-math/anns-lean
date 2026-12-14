module

public import ANNS.ChapterI.GaugeTrans

/-! # I.7.26 — descent of local gauges to homeomorphisms over the base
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

namespace ANNS.CousinData.Change

variable {X G ι κ τ α : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  {c : Cocycle ι X G} {d : Cocycle κ X G} {e : Cocycle τ X G}
variable {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [IsTopologicalGroup G]

variable (D : Change c d α)

def changeCharts :
    D.source.cocycle.ChartSpace (F := F) ≃ₜ D.target.cocycle.ChartSpace (F := F) :=
  D.source.cocycle.chartSpaceGaugeHomeomorph D.ψ D.cont

theorem preserves (h : D.Compatible) (a b : D.source.cocycle.ChartSpace (F := F)) :
    D.source.gluingMap a = D.source.gluingMap b ↔
      D.target.gluingMap (D.changeCharts a) = D.target.gluingMap (D.changeCharts b) := by
  rw [D.source.gluingMap_eq_iff,D.target.gluingMap_eq_iff,
    D.source.cocycle.gauge_gluingRelation D.ψ D.cont]
  rcases a with ⟨i,⟨⟨x,hi⟩,v⟩⟩
  rcases b with ⟨j,⟨⟨y,hj⟩,w⟩⟩
  change (x = y ∧ D.ψ i x • v =
    (D.ψ i y * c.transition (D.l i) (D.l j) y * (D.ψ j y)⁻¹) • (D.ψ j y • w)) ↔
    (x = y ∧ D.ψ i x • v = d.transition (D.r i) (D.r j) y • (D.ψ j y • w))
  by_cases hxy : x = y
  · subst y
    rw [h i j x hi hj]
  · simp [hxy]

def glue (h : D.Compatible) : c.TotalSpace (F := F) ≃ₜ d.TotalSpace (F := F) :=
  D.source.isQuotientMap_gluingMap.homeomorph.symm.trans
    ((Homeomorph.Quotient.congr D.changeCharts (D.preserves h)).trans
      D.target.isQuotientMap_gluingMap.homeomorph)

theorem glue_map (h : D.Compatible) (a : D.source.cocycle.ChartSpace (F := F)) :
    D.glue h (D.source.gluingMap a) = D.target.gluingMap (D.changeCharts a) := by
  change D.glue h (D.source.isQuotientMap_gluingMap.homeomorph (Quotient.mk _ a)) = _
  simp only [glue,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

theorem glue_lift (h : D.Compatible) (a : α) (x : X) (hx : x ∈ D.W a) (v : F) :
    D.glue h (c.chartLift (D.l a) (⟨x,D.left a hx⟩,v)) =
      d.chartLift (D.r a) (⟨x,D.right a hx⟩,D.ψ a x • v) :=
  D.glue_map h ⟨a,(⟨x,hx⟩,v)⟩

theorem glue_over (h : D.Compatible) (z : c.TotalSpace (F := F)) :
    d.projection (D.glue h z) = c.projection z := by
  obtain ⟨a,rfl⟩ := D.source.gluingMap_surjective z
  rw [D.glue_map h]
  rfl

end ANNS.CousinData.Change
