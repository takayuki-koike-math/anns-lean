import ANNS.ChapterI.EuclideanLaplacianSelfAdjoint

/-! A three-dimensional base and a rank-two complex trivial bundle.
The equations below concern genuine L2 classes and the full adjoint domain.
They require no regularity or self-adjointness assumption on the solution. -/

noncomputable section
open MeasureTheory TemperedDistribution ANNS.EuclideanLaplacian
open scoped SchwartzMap

abbrev Base3 := EuclideanSpace ℝ (Fin 3)
abbrev Fiber2 := EuclideanSpace ℂ (Fin 2)
abbrev VectorL2 := Lp Fiber2 2 (volume : Measure Base3)

example (g : VectorL2) : ∃! u : VectorL2,(u,g) ∈ (poisson (E := Base3) (F := Fiber2)).graph := by
  refine ⟨inverse g,inverse_graph g,?_⟩
  intro u hu
  exact solution_unique ((poisson_graph u g).mp hu) (solution_spec g)

example (u : VectorL2) :
    u ∈ (maximal (E := Base3) (F := Fiber2)).adjoint.domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM Fiber2 volume 2 u) := maximal_adjoint_domain u

example (f : 𝓢(Base3,Fiber2)) :
    inverse (f.toLp 2 volume)=(inverseSchwartz f).toLp 2 volume := inverse_toLp_schwartz f

example (g : VectorL2) :
    MemSobolev 2 2 (Lp.toTemperedDistributionCLM Fiber2 volume 2 (inverse g)) := solution_h2 g
