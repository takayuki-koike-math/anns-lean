module

public import ANNS.ChapterI.ManifoldSimplexCurrents

/-! # Finite smooth chains have explicit compact carriers on a general manifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents
open SmoothBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {m : ℕ}

def chainCarrier (s : NearSimplex E M m →₀ ℂ) : Compacts M :=
  ⟨⋃ σ ∈ s.support,σ.map '' SimplexCurrents.simplex m,
    s.support.isCompact_biUnion (fun σ _ ↦ image_compact σ)⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldChainCarriersLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldChainCarriersLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldChainCarriersLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldChainCarriersLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

theorem chainCurrent_vanishes_off_carrier (s : NearSimplex E M m →₀ ℂ) (f : SmoothForms (m := m) A)
    (hf : ∀ y ∈ chainCarrier s,scalarForm A f y=0) : chainCurrent A s f=0 := by
  classical
  simp only [chainCurrent,Finsupp.linearCombination_apply,Finsupp.sum,
    sum_apply,smul_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [current_vanishes_off_image A σ f (fun y hy ↦
    hf y (mem_iUnion.mpr ⟨σ,mem_iUnion.mpr ⟨hσ,hy⟩⟩)),smul_zero]

end ANNS.ManifoldSimplexCurrents
