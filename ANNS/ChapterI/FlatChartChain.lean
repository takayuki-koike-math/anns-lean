module

public import ANNS.ChapterI.ManifoldExteriorPullback

/-! # I.8.42. Tangent chain rule between two nonpreferred charts. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)


open ChartTangentMaps
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem chart_chain {f : N → M} (a : OpenPartialHomeomorph M E) (b : OpenPartialHomeomorph N F)
    (ha : a ∈ IsManifold.maximalAtlas J ∞ M) (hb : b ∈ IsManifold.maximalAtlas L ∞ N)
    (hf : ContMDiff L J ∞ f) {y : F} (hy : y ∈ b.target) (hx : f (b.symm y) ∈ a.source) (v : F) :
    inverseTangent a (a (f (b.symm y))) (fderiv ℝ (a ∘ f ∘ b.symm) y v)=
      mfderiv L J f (b.symm y) (inverseTangent b y v) := by
  have hd := ((chart_mdifferentiable b hb).2.mdifferentiableAt (b.open_target.mem_nhds hy))
  have h := hf.mdifferentiable (by simp) (b.symm y)
  rw [ManifoldExteriorDerivative.chart_comp_fderiv a ha (f ∘ b.symm) hx (h.comp y hd),
    mfderiv_comp y h hd]
  have hr := congrArg (fun A ↦ A (mfderiv L J f (b.symm y) (inverseTangent b y v)))
    ((chart_mdifferentiable a ha).symm_comp_deriv hx)
  exact hr

end ANNS.FlatMaps
