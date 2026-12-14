module

public import ANNS.ChapterI.SmoothingMove

/-! # I.8.12. Preservation of previously smooth germs and smoothing on the core of a bump. -/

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

variable {k : M → F}

omit [SigmaCompactSpace M] in
theorem shifted_smooth (hf : Continuous f) (he : MapsTo f (tsupport b) (C₀ a).source)
    (hk : ContMDiff J L ∞ k)
    (ht : ∀ x,x ∈ tsupport b → moved a b f k 1 x ∈ (C₀ a).target)
    (x : M) (h : ContMDiffAt J L ∞ f x ∨ (⇑b : M → ℝ) =ᶠ[𝓝 x] 1) :
    ContMDiffAt J L ∞ (fun y ↦ shift a b f k (1,y)) x := by
  by_cases hx : x ∈ tsupport b
  · have hs : f x ∈ (C₀ a).source := he hx
    have hm : ContMDiffAt J L ∞ (moved a b f k 1) x := by
      rcases h with h|h
      · have h₁ : ContMDiffAt J L ∞ (C₀ a ∘ f) x :=
          (contMDiffOn_chart.contMDiffAt ((C₀ a).open_source.mem_nhds hs)).comp x h
        have h₂ : ContMDiffAt J L ∞ (localized a b f) x := (b.contMDiff x).smul h₁
        have h₃ := (b.contMDiff x).smul ((hk x).sub h₂)
        apply (h₁.add h₃).congr_of_eventuallyEq
        exact Eventually.of_forall fun y ↦ by rw [moved,show ((1:unitInterval):ℝ) = 1 from rfl,one_mul]; rfl
      · apply (hk x).congr_of_eventuallyEq
        filter_upwards [h] with y hy
        change b y=1 at hy
        simp [moved,localized,hy]
    have hi : ContMDiffAt L L ∞ (C₀ a).symm (moved a b f k 1 x) :=
      contMDiffOn_chart_symm.contMDiffAt ((C₀ a).open_target.mem_nhds (ht x hx))
    apply (hi.comp x hm).congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((C₀ a).open_source.mem_nhds hs)] with y hy
    simp only [shift,comp_apply,ite_eq_left (show f y ∈ (C₀ a).source from hy)]
  rcases h with h|h
  · apply h.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
    exact shift_off a b f k 1 (.inr (.inl hy))
  exact (hx (subset_tsupport b (show b x ≠ 0 from ne_of_eq_of_ne h.eq_of_nhds one_ne_zero))).elim

end ANNS.RelativeSmoothing
