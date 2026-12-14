module

public import ANNS.ChapterI.ManifoldSimplexStokes
public import Mathlib.Analysis.Convex.Measure

/-! # Simplex integration depends only on the map on the closed simplex

The simplex is convex, so its frontier has Lebesgue measure zero by mathlib.
On its interior equal extensions have equal pullbacks. This removes both
the extension map and its chosen open neighborhood from the integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace ANNS.SimplexCurrents

theorem simplex_convex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  change (∑ i,(a*x i+b*y i)) ≤ 1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem simplex_ae_mem_interior (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (simplex n),x ∈ interior (simplex n) := by
  have hnull := (simplex_convex n).addHaar_frontier volume
  have hnot : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),x ∉ frontier (simplex n) := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [ae_restrict_mem (simplex_isClosed n).measurableSet,ae_restrict_of_ae hnot] with x hx hn
  by_contra hi
  exact hn ⟨subset_closure hx,hi⟩

end ANNS.SimplexCurrents

namespace ANNS.ManifoldExteriorDerivative

variable {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℕ}

theorem pullback_eq_of_eventuallyEq {σ τ : V → M} {x : V}
    (h : σ =ᶠ[𝓝 x] τ) (hσ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) σ x)
    (hτ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) τ x) (η : Section (E := E) (M := M) p) :
    pullback σ η x=pullback τ η x := by
  let c := chartAt E (σ x)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : σ x ∈ c.source := mem_chart_source E (σ x)
  have he : σ x=τ x := h.eq_of_nhds
  have ht : τ x ∈ c.source := he ▸ hs
  rw [pullback_chart c hc σ η hs hσ,pullback_chart c hc τ η ht hτ]
  have hh : (c ∘ σ) =ᶠ[𝓝 x] (c ∘ τ) := h.fun_comp c
  unfold FormPullback.pullback
  rw [hh.fderiv_eq,hh.eq_of_nhds]

end ANNS.ManifoldExteriorDerivative

namespace ANNS.ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {m : ℕ}

theorem current_eq_of_eqOn (σ τ : NearSimplex E M m)
    (h : EqOn σ.map τ.map (SimplexCurrents.simplex m)) : current A σ=current A τ := by
  apply ContinuousLinearMap.ext
  intro η
  rw [current_apply,current_apply]
  apply integral_congr_ae
  filter_upwards [SimplexCurrents.simplex_ae_mem_interior m] with x hx
  have he : σ.map =ᶠ[𝓝 x] τ.map :=
    Filter.Eventually.mono (isOpen_interior.mem_nhds hx) (fun y hy ↦ h (interior_subset hy))
  have hs := (σ.smooth.contMDiffAt (σ.isOpen.mem_nhds (σ.contains (interior_subset hx)))).mdifferentiableAt (by simp)
  have ht := (τ.smooth.contMDiffAt (τ.isOpen.mem_nhds (τ.contains (interior_subset hx)))).mdifferentiableAt (by simp)
  exact congrArg (fun (ζ : (Fin m → ℝ) [⋀^Fin m]→L[ℝ] ℂ) ↦ ζ (fun i ↦ Pi.single i 1))
    (ManifoldExteriorDerivative.pullback_eq_of_eventuallyEq he hs ht (scalarForm A η))

end ANNS.ManifoldSimplexCurrents
