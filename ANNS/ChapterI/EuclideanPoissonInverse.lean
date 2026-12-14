module

public import ANNS.ChapterI.EuclideanLaplacian
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Bounded actual L2 inverse of the Euclidean normalized Poisson operator

Distributional uniqueness makes the constructed solution linear. The proved
closedness of the maximal differential graph, together with the closed graph
theorem, supplies its continuity. No bounded-inverse hypothesis is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.EuclideanLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def solutionLM : Lp F 2 (volume : Measure E) →ₗ[ℂ] Lp F 2 (volume : Measure E) where
  toFun := solution
  map_add' g h := (solution_eq_iff _ _).mpr (by simp only [map_add,solution_spec])
  map_smul' c g := (solution_eq_iff _ _).mpr (by simp only [map_smul,solution_spec,RingHom.id_apply])

theorem solutionLM_graph :
    ((solutionLM (E := E) (F := F)).graph : Set (Lp F 2 (volume : Measure E) × Lp F 2 (volume : Measure E)))=
      Prod.swap ⁻¹' ((poisson (E := E) (F := F)).graph : Set (Lp F 2 (volume : Measure E) × Lp F 2 (volume : Measure E))) := by
  ext ⟨g,u⟩
  change (g,u) ∈ (solutionLM (E := E) (F := F)).graph ↔
    (u,g) ∈ (poisson (E := E) (F := F)).graph
  rw [LinearMap.mem_graph_iff]
  change u=solution g ↔ (u,g) ∈ (poisson (E := E) (F := F)).graph
  rw [eq_comm,poisson_graph,solution_eq_iff]

def inverse : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  ContinuousLinearMap.ofIsClosedGraph (g := solutionLM) (by
    rw [solutionLM_graph]
    exact poisson_closed.preimage continuous_swap)

theorem inverse_apply (g : Lp F 2 (volume : Measure E)) : inverse g=solution g := rfl

theorem inverse_graph (g : Lp F 2 (volume : Measure E)) :
    (inverse g,g) ∈ (poisson (E := E) (F := F)).graph :=
  (poisson_graph _ _).mpr (solution_spec g)

theorem inverse_injective : Injective (inverse (E := E) (F := F)) := by
  intro g h he
  apply DistributionRealization.embedding_injective volume
  rw [← solution_spec g,← solution_spec h]
  exact congrArg (fun u ↦ besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u)) he

theorem inverse_norm_le (g : Lp F 2 (volume : Measure E)) :
    ‖inverse g‖ ≤ ‖inverse (E := E) (F := F)‖*‖g‖ := inverse.le_opNorm g

theorem inverse_range : (inverse (E := E) (F := F)).range=(poisson (E := E) (F := F)).domain := by
  ext u
  constructor
  · rintro ⟨g,rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (inverse_graph g)
  · intro hu
    obtain ⟨g,hg⟩ := LinearPMap.mem_domain_iff.mp hu
    exact ⟨g,(solution_eq_iff _ _).mpr ((poisson_graph _ _).mp hg)⟩

theorem inverse_denseRange : DenseRange (inverse (E := E) (F := F)) := by
  have he : Set.range (inverse (E := E) (F := F))=
      ((poisson (E := E) (F := F)).domain : Set (Lp F 2 (volume : Measure E))) := by
    exact congrArg SetLike.coe inverse_range
  rw [DenseRange,he]
  exact poisson_dense

theorem inverse_sobolev {s : ℝ} (g : Lp F 2 (volume : Measure E))
    (hg : MemSobolev s 2 (Lp.toTemperedDistributionCLM F volume 2 g)) :
    MemSobolev (s+2) 2 (Lp.toTemperedDistributionCLM F volume 2 (inverse g)) := solution_regular g hg

end ANNS.EuclideanLaplacian
