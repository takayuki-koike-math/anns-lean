module

public import ANNS.ChapterI.LocalLp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Compactness.LocallyCompact

/-! # Continuous local data are locally Lp

The proof uses compact neighborhoods and the actual restricted measure.
It applies to arbitrary normed fibers and every finite-on-compacts measure.
-/

@[expose] public section
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.LocalLp

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)

omit [LocallyCompactSpace X] in
theorem continuousOn_compact {K : Set X} {f : X → F} (hK : IsCompact K)
    (hf : ContinuousOn f K) : MemLp f p (μ.restrict K) := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono (fun x hx ↦ hC x hx))

theorem continuousOn {U : Set X} {f : X → F} (hU : IsOpen U)
    (hf : ContinuousOn f U) : On f p μ U := by
  apply (on_iff_nhds hU).mpr
  intro x hx
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_between (isCompact_singleton (x := x)) hU
    (singleton_subset_iff.mpr hx)
  refine ⟨K,mem_of_superset (isOpen_interior.mem_nhds (hxK (mem_singleton x))) interior_subset,?_⟩
  exact continuousOn_compact μ p hK (hf.mono hKU)

end ANNS.LocalLp
