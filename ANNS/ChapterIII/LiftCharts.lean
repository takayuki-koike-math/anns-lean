module

public import ANNS.ChapterIII.AtlasOpenMaps
public import ANNS.ChapterIII.AtlasDimension
public import Mathlib.Topology.Covering.Basic

/-! # ANNS III.2.3(i–ii). Pulling the atlas back along any local homeomorphism -/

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

namespace Lift

variable (B : Atlas Y) (h : IsLocalHomeomorph F)

def chart (p : X) : Chart X :=
  ⟨(B.chart (F p)).dim,(h.localInverseAt p).symm.trans (B.chart (F p)).e⟩

theorem mem (p : X) : p ∈ (chart B h p).e.source := by
  refine ⟨h.self_mem_localInverseAt_target,?_⟩
  exact (congrFun (h.localInverseAt_symm p) p).symm ▸ B.mem (F p)

theorem coord (p z : X) : (chart B h p).e z = (B.chart (F p)).e (F z) :=
  congrArg (B.chart (F p)).e (congrFun (h.localInverseAt_symm p) z)

theorem image {p z : X} (hz : z ∈ (chart B h p).e.source) :
    F z ∈ (B.chart (F p)).e.source :=
  (congrFun (h.localInverseAt_symm p) z) ▸ hz.2

theorem near {p z : X} (hz : z ∈ (chart B h p).e.source) :
    F ∘ (chart B h p).e.symm =ᶠ[𝓝 ((B.chart (F p)).e (F z))] (B.chart (F p)).e.symm := by
  have hx : F z ∈ (h.localInverseAt p).source := by
    rw [← congrFun (h.localInverseAt_symm p) z]
    exact (h.localInverseAt p).map_target hz.1
  filter_upwards [((B.chart (F p)).e.tendsto_symm (image B h hz)).eventually
    ((h.localInverseAt p).open_source.eventually_mem hx)] with w hw
  exact h.apply_localInverseAt_of_mem hw

def atlas : Atlas X where
  chart := chart B h
  mem := mem B h
  transition p q z hp hq := by
    refine ⟨continuousAt_id,?_⟩
    have ht := (B.transition _ _ (image B h hp) (image B h hq)).2
    rw [coord B h p z]
    apply ht.congr
    filter_upwards [near B h hp] with w hw
    exact ((coord B h q _).trans (congrArg (B.chart (F q)).e hw)).symm

theorem dim (y : X) : (atlas B h).dim y = B.dim (F y) := rfl

theorem projection : (atlas B h).Regular B F := by
  intro z
  refine ⟨h.continuous.continuousAt,?_⟩
  change AnalyticAt ℂ ((B.chart (F z)).e ∘ F ∘ (chart B h z).e.symm) ((chart B h z).e z)
  rw [coord]
  apply (Chart.identity (B.mem (F z))).2.congr
  filter_upwards [near B h (mem B h z)] with w hw
  exact congrArg (B.chart (F z)).e hw.symm

end Lift

end Atlas

end ANNS.ChapterIII.ComplexGeometry
