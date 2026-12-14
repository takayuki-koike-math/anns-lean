module

public import ANNS.ChapterI.EuclideanPoissonSymmetry
public import ANNS.ChapterI.UnboundedAdjoint

/-! # Actual von Neumann self-adjointness of the Euclidean Poisson operator

Symmetry of the bounded inverse extends from Schwartz functions by density.
Its full range of right-hand sides then proves equality of the maximal
differential operator with its actual adjoint, including the H2 domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function MeasureTheory Topology TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.EuclideanLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem inverse_symmetric (u v : Lp F 2 (volume : Measure E)) :
    inner ℂ (inverse u) v=inner ℂ u (inverse v) := by
  apply (SchwartzMap.denseRange_toLpCLM (F := F) (μ := (volume : Measure E)) (p := 2) (by norm_num)).induction_on₂
    (p := fun u v ↦ inner ℂ (inverse u) v=inner ℂ u (inverse v))
  · exact isClosed_eq ((inverse.continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner (inverse.continuous.comp continuous_snd))
  · exact inverse_schwartz_symmetric

theorem poisson_pairing {u v a b : Lp F 2 (volume : Measure E)}
    (hu : (u,a) ∈ (poisson (E := E) (F := F)).graph)
    (hv : (v,b) ∈ (poisson (E := E) (F := F)).graph) : inner ℂ a v=inner ℂ u b := by
  have he : inverse a=u := (solution_eq_iff _ _).mpr ((poisson_graph _ _).mp hu)
  have hf : inverse b=v := (solution_eq_iff _ _).mpr ((poisson_graph _ _).mp hv)
  rw [← he,← hf]
  exact (inverse_symmetric a b).symm

theorem poisson_selfAdjoint : (poisson (E := E) (F := F)).adjoint=poisson (E := E) (F := F) := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (poisson_dense (E := E) (F := F))]
  ext p
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h
    have he : p.1=inverse p.2 := by
      apply ext_inner_left ℂ
      intro g
      have hg := sub_eq_zero.mp (h _ _ (inverse_graph g))
      rw [inverse_symmetric] at hg
      exact hg
    change (p.1,p.2) ∈ (poisson (E := E) (F := F)).graph
    rw [he]
    exact inverse_graph p.2
  · intro h u v huv
    exact sub_eq_zero.mpr (poisson_pairing huv h)

theorem poisson_adjoint_domain (u : Lp F 2 (volume : Measure E)) :
    u ∈ (poisson (E := E) (F := F)).adjoint.domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) := by
  rw [poisson_selfAdjoint,poisson_domain]

end ANNS.EuclideanLaplacian
