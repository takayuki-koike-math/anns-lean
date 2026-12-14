module

public import ANNS.ChapterI.LocallyLp

/-! # Neighborhood form of the existing local Lp definition

On an open domain, the established local Lp condition using relative
neighborhoods is equivalent to the condition using ordinary neighborhoods.
This adapter keeps periodic lifts and local regularity in the same local Lp
space as the previously constructed bundle coordinate classes.
-/

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.LocalLp

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] {μ : Measure X} {p : ℝ≥0∞}

theorem on_iff_nhds {U : Set X} {f : X → F} (hU : IsOpen U) :
    On f p μ U ↔ ∀ x ∈ U,∃ V ∈ 𝓝 x,MemLp f p (μ.restrict V) := by
  constructor <;> intro hf x hx <;>
    simpa only [hU.nhdsWithin_eq hx] using hf x hx

end ANNS.LocalLp
