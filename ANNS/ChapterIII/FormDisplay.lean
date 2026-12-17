module

public import ANNS.ChapterIII.FrameMatrix
public import ANNS.ChapterIII.FormColumns

/-! # ANNS III.2.17. An arbitrary admissible chart and holomorphic frame on a common open subset. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

structure Display where
  chart : Chart X
  admitted : A.Admits chart
  T : Opens X
  frame : P.Frame T
  base : Opens X
  source : ∀ ⦃x : X⦄, x ∈ base → x ∈ chart.e.source
  valid : base ≤ T

def display (a : Chart X) (ha : A.Admits a) {T : Opens X} (e : P.Frame T) : P.Display where
  chart := a
  admitted := ha
  T := T
  frame := e
  base := ⟨a.e.source,a.e.open_source⟩ ⊓ T
  source := fun _ h ↦ h.1
  valid := fun _ h ↦ h.2

theorem displays_cover (x : X) : ∃ a : P.Display, x ∈ a.base := by
  obtain ⟨i,hi⟩ := P.cover x
  exact ⟨P.display (A.chart x) (A.admits_chart x) (P.localFrame i),A.mem x,hi⟩

namespace Display

variable {P} (a b : P.Display)

abbrev dim := a.chart.dim

abbrev e : OpenPartialHomeomorph X (H a.dim) := a.chart.e

def domain : Opens (H a.dim) :=
  ⟨a.e.target ∩ a.e.symm ⁻¹' (a.base : Set X),a.e.symm.isOpen_inter_preimage a.base.isOpen⟩

theorem to_domain (hx : x ∈ a.base) : a.e x ∈ a.domain :=
  ⟨a.e.map_source (a.source hx),show a.e.symm (a.e x) ∈ a.base by rwa [a.e.left_inv (a.source hx)]⟩

theorem from_domain {y : H a.dim} (hy : y ∈ a.domain) : a.e.symm y ∈ a.base := hy.2

def cut (U : Opens X) : P.Display :=
  { a with
    base := a.base ⊓ U
    source := fun _ h ↦ a.source h.1
    valid := inf_le_left.trans a.valid }

theorem cut_le (U : Opens X) : (a.cut U).base ≤ a.base := inf_le_left

theorem cut_in (U : Opens X) : (a.cut U).base ≤ U := inf_le_right

theorem analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : X → E} {y : H a.dim} (hy : y ∈ a.domain) (hf : A.Good f (a.e.symm y)) :
    AnalyticAt ℂ (f ∘ a.e.symm) y := by
  have h : AnalyticAt ℂ (f ∘ a.e.symm) (a.e (a.e.symm y)) :=
    (Atlas.good_iff a.admitted (a.source (a.from_domain hy))).mp hf
  rwa [a.e.right_inv hy.1] at h

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
