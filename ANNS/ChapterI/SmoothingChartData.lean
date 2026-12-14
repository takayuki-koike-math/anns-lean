module

public import ANNS.ChapterI.SmoothingGraph

/-! # I.8.12. Relative approximation of a compactly supported chart expression. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {f : M → N} {S : Set M} {p : M} (a : N) (b : SmoothBumpFunction 𝓘(ℝ,E) p)

/-- Local ambient extensions are enough. They may take values in the manifold itself. -/
def Extends (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F N]
    (f : M → N) (S : Set M) : Prop :=
  ∀ x ∈ S,∃ U ∈ 𝓝 x,∃ g : M → N, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U ∧ EqOn g f (U ∩ S)

def localized (f : M → N) (x : M) := b x • C₀ a (f x)

omit [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem localized_zero {x : M} (hx : x ∉ tsupport b) :
    localized (F:=F) a b f =ᶠ[𝓝 x] 0 := by
  filter_upwards [isClosed_tsupport b |>.isOpen_compl.mem_nhds hx] with y hy
  have hb : b y = 0 := not_not.mp fun h ↦ hy (subset_tsupport b h)
  simp [localized,hb]

omit [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem localized_continuous (hf : Continuous f) (he : MapsTo f (tsupport b) (C₀ a).source) :
    Continuous (localized (F:=F) a b f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport b
  · exact b.continuous.continuousAt.smul (((C₀ a).continuousAt (he hx)).comp hf.continuousAt)
  exact (show ContinuousAt (0 : M → F) x from continuousAt_const).congr (localized_zero (F:=F) a b hx).symm

omit [SigmaCompactSpace M] in
theorem localized_extends (hl : Extends E F f S) (he : MapsTo f (tsupport b) (C₀ a).source) :
    ∀ x ∈ S,∃ U ∈ 𝓝 x,∃ g : M → F,ContMDiffOn J L ∞ g U ∧ EqOn g (localized (F:=F) a b f) (U ∩ S) := by
  intro x hx
  by_cases ht : x ∈ tsupport b
  · obtain ⟨U,hU,g,hg,hs⟩ := hl x hx
    have hu : g x ∈ (C₀ a).source := (hs ⟨mem_of_mem_nhds hU,hx⟩).symm ▸ he ht
    have hv := (hg.contMDiffAt hU).continuousAt.preimage_mem_nhds
      ((C₀ a).open_source.mem_nhds hu)
    refine ⟨_,inter_mem hU hv,localized (F:=F) a b g,?_,fun y hy ↦ ?_⟩
    · exact b.contMDiff.contMDiffOn.smul
        (contMDiffOn_chart.comp (hg.mono inter_subset_left) (fun _ h ↦ h.2))
    · exact congrArg (fun z ↦ b y • C₀ a z) (hs ⟨hy.1.1,hy.2⟩)
  exact ⟨_,(localized_zero (F:=F) (f:=f) a b ht).eventually,fun _ ↦ 0,contMDiffOn_const,fun _ h ↦ h.1.symm⟩

theorem chart_approx (hf : Continuous f) (hs : IsClosed S) (hl : Extends E F f S)
    (he : MapsTo f (tsupport b) (C₀ a).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : M → F, ContMDiff J L ∞ k ∧ EqOn k (localized (F:=F) a b f) S ∧
      ∀ x, ‖k x - localized (F:=F) a b f x‖ < ε := by
  obtain ⟨k,hk,hc,heq,_⟩ := WhitneyVectorApproximation.exists_relative_approximation_of_local
    (localized_continuous a b hf he) hs (localized_extends a b hl he) continuous_const (fun _ ↦ hε)
  exact ⟨k,hk,heq,fun x ↦ by rw [← dist_eq_norm];exact hc x⟩

end ANNS.RelativeSmoothing
