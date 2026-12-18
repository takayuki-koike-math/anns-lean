module

public import ANNS.ChapterIII.PshAtlas
public import ANNS.ChapterIII.ReducedPull
public import ANNS.ChapterIII.ReductionAtlas
public import Oka.SteinSubspaces

/-! # ANNS III.2.87. A local embedding for the function sheaf of the reduction, using the existing Oka presentation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

structure Patch (A : Functions X) (x : X) where
  base : Opens X
  mem : x ∈ base
  dim : ℕ
  j : X → H dim
  pres : Presentation (onOpen A base) (fun p : base ↦ j p.val)

namespace Patch

theorem exists_of (e : LocalEmbeddings A) (x : X) : Nonempty (Patch A x) := by
  obtain ⟨U,hx,n,j,hj⟩ := e x
  let g (z : X) := if hz : z ∈ U then j ⟨z,hz⟩ else 0
  refine ⟨U,hx,n,g,?_⟩
  simpa [g] using hj

variable (a : Patch A x)

def cut (h : V ≤ a.base) (hx : x ∈ V) : Patch A x where
  base := V
  mem := hx
  dim := a.dim
  j := a.j
  pres := (chart_of_le A h).presentation a.pres

theorem continuousAt (a : Patch A x) : ContinuousAt a.j x := by
  rw [← continuousWithinAt_iff_continuousAt (a.base.isOpen.mem_nhds a.mem),
    continuousWithinAt_iff_continuousAt_domRestrict _ a.mem]
  exact a.pres.embedding.continuous.continuousAt

theorem on_base : ContinuousOn a.j a.base :=
  continuousOn_iff_continuous_domRestrict.mpr a.pres.embedding.continuous

def range (a : Patch A x) : Set (H a.dim) := a.j '' (a.base : Set X)

theorem range_eq : a.range = Set.range (fun p : a.base ↦ a.j p.val) :=
  (image_eq_range _ _)

theorem analytic (z : H a.dim) (hz : z ∈ a.range) : Oka.Second.AnalyticSetAt a.range z := by
  rw [a.range_eq] at hz ⊢
  obtain ⟨p,rfl⟩ := hz
  exact a.pres.analytic p

theorem locallyClosed : IsLocallyClosed a.range := Oka.Stein.locallyClosed a.analytic

theorem center : a.j x ∈ a.range := mem_image_of_mem _ a.mem

end Patch

end ANNS.ChapterIII.Plurisubharmonic.Space
