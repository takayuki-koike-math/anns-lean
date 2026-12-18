module

public import ANNS.ChapterIII.OkaOpenChart
public import ANNS.ChapterIII.OkaQuotientChart
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # ANNS III.2.45. Stein neighbourhoods for all reduced complex spaces -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace ReducedFunctions

open Oka Oka.Stein

variable (h : IsComplexSpace R) (hr : Reduced R)

theorem embeddings : Oka.Grauert.LocalEmbeddings (functions h hr) := by
  intro x
  let P := h.patch x
  let ht := P.ideal.isComplexSpace (example_2_3_domain P.domain) P.coherent.1
  let j := inverse P.i
  refine ⟨OpenLift.image P.i,⟨P.center,P.atCenter⟩,P.dim,coordinates P.ideal ∘ j,?_⟩
  exact Oka.Grauert.Chart.presentation (open_chart P.i h hr ht)
    (presentation P.ideal ht (reduced_open P.i hr) P.coherent)

theorem atlas : Oka.Grauert.Atlas (functions h hr) :=
  letI := remark_2_30 h
  (embeddings h hr).atlas

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
