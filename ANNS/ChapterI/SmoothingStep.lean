module

public import ANNS.ChapterI.SmoothingGerms

/-! # I.8.12. One relative smoothing step with control of the whole homotopy. -/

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

theorem one_step {G : Set (M × N)} (ho : IsOpen G) (hg : ∀ x,(x,f x) ∈ G)
    (hf : Continuous f) (hs : IsClosed S) (hl : Extends E F f S)
    (he : MapsTo f (tsupport b) (C₀ a).source) :
    ∃ D : unitInterval × M → N, Continuous D ∧ (∀ x,D (0,x)=f x) ∧
      (∀ t x,x ∈ S ∨ x ∉ tsupport b → D (t,x)=f x) ∧
      (∀ t x,(x,D (t,x)) ∈ G) ∧
      ∀ x, ContMDiffAt J L ∞ f x ∨ (⇑b : M → ℝ) =ᶠ[𝓝 x] 1 →
        ContMDiffAt J L ∞ (fun y ↦ D (1,y)) x := by
  obtain ⟨ε,hε,hw⟩ := precision hf ho hg (C₀ a) b.hasCompactSupport he
  obtain ⟨k,hk,hs',hc⟩ := chart_approx a b hf hs hl he hε
  have h := shift_control a b hg hw hc he
  refine ⟨shift a b f k,shift_continuous a b hf he hk (fun t x ↦ (h t x).2),
    fun x ↦ shift_off a b f k 0 (.inl rfl),?_,fun t x ↦ (h t x).1,
    shifted_smooth a b hf he hk (fun x ↦ (h 1 x).2)⟩
  intro t x hx
  exact shift_off a b f k t (.inr (hx.symm.imp_right (fun h ↦ hs' h)))

end ANNS.RelativeSmoothing
