module

public import ANNS.ChapterIII.PshAtlas

/-! # ANNS III.2.83. Propagation of finite values across changes of charts and on each connected component. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

theorem closure_coords (hx : x ∈ a.e.source) :
    a.e x ∈ closure {z | u (a.e.symm z) ≠ ⊥} ↔ x ∈ closure {y | u y ≠ ⊥} := by
  rw [_root_.mem_closure_iff,_root_.mem_closure_iff]
  constructor
  · intro h W ho hw
    obtain ⟨z,hz,hz'⟩ := h (coordsOn a W) (open_coords a ho) (mem_coords hx hw)
    exact ⟨_,hz.2,hz'⟩
  intro h W ho hw
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := h (a.e.source ∩ a.e ⁻¹' W) (a.e.isOpen_inter_preimage ho) ⟨hx,hw⟩
  refine ⟨a.e y,hy',?_⟩
  change u (a.e.symm (a.e y)) ≠ ⊥
  rwa [a.e.left_inv hy]

theorem PshOn.closure_inside (h : A.PshOn u U) (ho : IsOpen U) (hx : x ∈ U)
    (hc : x ∈ closure {y | u y ≠ ⊥}) : x ∈ interior (closure {y | u y ≠ ⊥}) := by
  let a := A.chart x
  have hm : x ∈ a.e.source := A.mem x
  have hp := psh_coords (A.admits_chart x) h
  obtain ⟨W,hw,hw',he,_⟩ := hp.local_ball MeasureTheory.volume (open_coords a ho)
    (mem_coords hm hx) ((closure_coords hm).mpr hc)
  have he' := dense_finite hw' he
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (inter_mem (a.e.open_source.mem_nhds hm) (a.e.continuousAt hm hw)) ?_
  rintro y ⟨hy,hy'⟩
  exact (closure_coords hy).mp (he' hy')

def NontrivialComponents (U : Set X) (u : X → WithBot ℝ) : Prop :=
  ∀ x ∈ U,∃ y ∈ connectedComponentIn U x,u y ≠ ⊥

theorem PshOn.dense (h : A.PshOn u U) (ho : IsOpen U) (hn : NontrivialComponents U u) :
    U ⊆ closure {y | u y ≠ ⊥} := by
  intro x hx
  let S := connectedComponentIn U x
  let T := {y | u y ≠ ⊥}
  have hs : S ⊆ U := connectedComponentIn_subset _ _
  obtain ⟨y,hy,he⟩ := hn x hx
  have hS : IsPreconnected S := isPreconnected_connectedComponentIn
  have h' : S ⊆ interior (closure T) := by
    refine hS.subset_of_closure_inter_subset isOpen_interior
      ⟨y,hy,h.closure_inside ho (hs hy) (subset_closure he)⟩ ?_
    rintro z ⟨hz,hz'⟩
    exact h.closure_inside ho (hs hz') (closure_minimal interior_subset isClosed_closure hz)
  exact interior_subset (h' (mem_connectedComponentIn hx))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
