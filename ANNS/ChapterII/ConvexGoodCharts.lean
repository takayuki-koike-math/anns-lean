module

public import ANNS.ChapterII.ConvexGoodHomeomorph
public import ANNS.ChapterII.GoodOpenAcyclic
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # II.3.81–83. Chart domains and good covers subordinate to charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem goodRefinements_of_chart_subset (e : OpenPartialHomeomorph X E)
    (W : Opens X) (hw : (W : Set X) ⊆ e.source) :
    T2Space (TopCat.of (W : Set X)) ∧ ParacompactSpace (TopCat.of (W : Set X)) ∧
      GoodRefinements (TopCat.of (W : Set X)) := by
  have hi : Topology.IsOpenEmbedding (Set.inclusion hw) :=
    .inclusion hw (W.isOpen.preimage continuous_subtypeVal)
  have hf := e.isOpenEmbedding_restrict.comp hi
  let : MetrizableSpace W := hf.isEmbedding.metrizableSpace
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  exact ⟨inferInstanceAs (T2Space W),inferInstanceAs (ParacompactSpace W),
    goodRefinements_of_openEmbedding (X := TopCat.of (W : Set X)) hf⟩

theorem leray_of_chart_cover (G : Type u) [AddCommGroup G]
    (hu : iSup U = ⊤) (h : Good U)
    (hc : ∀ i, ∃ e : OpenPartialHomeomorph X E, sets U i ⊆ e.source) :
    Leray (GX X G) U := by
  apply leray_of_goodRefinements G hu h
  intro q t _
  obtain ⟨e,he⟩ := hc (t 0)
  exact goodRefinements_of_chart_subset e (meet U t) (fun _ hx ↦ he (hx 0))

variable {f : X → E} (hf : Topology.IsOpenEmbedding f)

include hf in
theorem leray_of_openEmbedding (G : Type u) [AddCommGroup G]
    (hu : iSup U = ⊤) (h : Good U) : Leray (GX X G) U := by
  let : MetrizableSpace X := hf.isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact leray_of_goodRefinements G hu h (fun _ _ _ ↦
    ⟨inferInstance,inferInstance,goodRefinements_of_open_subset hf _⟩)

end ANNS.ChapterII.OrderedCech.TopologicalComparison
