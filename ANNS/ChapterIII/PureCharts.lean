module

public import ANNS.ChapterIII.AtlasDimension

/-! # ANNS III.2.1. The mathlib charted space of a pure-dimensional atlas -/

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

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

def coord (h : A.Pure n) (p : X) : OpenPartialHomeomorph X (H n) :=
  (show (A.chart p).dim = n from h p) ▸ (A.chart p).e

theorem recenter (p : X) : (⟨n,h.coord p⟩ : Chart X) = A.chart p := by
  have he : (A.chart p).dim = n := h p
  unfold coord
  generalize_proofs hh
  generalize A.chart p = a at *
  cases he
  rfl

theorem admitted (p : X) : A.Admits ⟨n,h.coord p⟩ := by
  rw [h.recenter]; exact A.admits_chart p

theorem mem (p : X) : p ∈ (h.coord p).source := by
  change p ∈ (⟨n,h.coord p⟩ : Chart X).e.source
  rw [h.recenter]
  exact A.mem _

/-- The atlas contains *all* compatible holomorphic charts of dimension n. -/
@[instance_reducible] def charted (h : A.Pure n) : ChartedSpace (H n) X where
  atlas := {e | A.Admits ⟨n,e⟩}
  chartAt := h.coord
  mem_chart_source := h.mem
  chart_mem_atlas := h.admitted

theorem mem_atlas {e : OpenPartialHomeomorph X (H n)} :
    letI := h.charted
    e ∈ _root_.atlas (H n) X ↔ A.Admits ⟨n,e⟩ := Iff.rfl

theorem chart_iff :
    A.RegularAt B F x ↔ ContinuousAt F x ∧
      AnalyticAt ℂ (k.coord (F x) ∘ F ∘ (h.coord x).symm) (h.coord x x) :=
  coordinates (h.admitted x) (k.admitted (F x)) (h.mem x) (k.mem (F x))

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
