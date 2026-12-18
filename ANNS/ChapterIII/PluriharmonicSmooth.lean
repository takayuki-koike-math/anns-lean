module

public import ANNS.ChapterIII.AtlasPluriharmonicSplit
public import ANNS.ChapterIII.GoodSmooth

/-! # ANNS III.2.77. Automatic smoothness in every admitted chart and for the induced mathlib manifold. -/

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

open Metric

theorem PluriharmonicOn.smooth (hp : A.PluriharmonicOn f U) (ho : IsOpen U)
    (ha : A.Admits a) (hx : x ∈ a.e.source) (hu : x ∈ U) :
    ContDiffAt ℝ ∞ (f ∘ a.e.symm) (a.e x) :=
  ((pluri_chart_on ha hp).smooth (open_coords a ho)).contDiffAt
    ((open_coords a ho).mem_nhds (mem_coords hx hu))

theorem Pure.pluri_smooth (h : A.Pure n) (hp : A.PluriharmonicOn f U)
    (ho : IsOpen U) (hx : x ∈ U) :
    letI := h.charted
    ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ f x := by
  let := h.charted
  exact _root_.contMDiffAt_iff.mpr ⟨(hp x hx).continuousAt,
    (hp.smooth ho (h.admitted x) (h.mem x) hx).contDiffWithinAt⟩

theorem Pure.pluri_global (h : A.Pure n) (hp : A.PluriharmonicOn f univ) :
    letI := h.charted
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℂ) ∞ f := by
  let := h.charted
  exact fun x ↦ h.pluri_smooth hp isOpen_univ (mem_univ x)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
