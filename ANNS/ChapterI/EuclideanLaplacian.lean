module

public import ANNS.ChapterI.DistributionRealizations
public import ANNS.ChapterI.LaplacianSobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace

/-! # Maximal Euclidean vector-valued Laplacian and normalized Poisson equation

The actual maximal L2 Laplacian has precisely the Bessel H2 domain. The
normalized positive operator `1 - (2*pi)^(-2) Delta` is Bessel potential of
order two and has a unique L2 solution for every L2 right-hand side. This
supplies an unconditional Euclidean theorem in any finite dimension and
with arbitrary complete complex Hilbert fibers, not general bundle gluing.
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

def maximal : Operator.Map (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) :=
  DistributionRealization.realization volume (LineDeriv.laplacianCLM ℂ E 𝓢'(E,F))

theorem maximal_graph (u v : Lp F 2 (volume : Measure E)) :
    (u,v) ∈ (maximal (E := E) (F := F)).graph ↔
      Δ (Lp.toTemperedDistributionCLM F volume 2 u)=Lp.toTemperedDistributionCLM F volume 2 v := by
  rw [maximal,DistributionRealization.realization_graph,DistributionRealization.mem_graph]
  simp only [TemperedDistribution.laplacianCLM_apply]

theorem maximal_closed : (maximal (E := E) (F := F)).IsClosed :=
  DistributionRealization.realization_closed volume _

theorem maximal_dense : Dense ((maximal (E := E) (F := F)).domain : Set (Lp F 2 (volume : Measure E))) := by
  apply DistributionRealization.realization_dense volume _ (fun f ↦ Δ f)
  intro f
  simp

theorem maximal_domain (u : Lp F 2 (volume : Measure E)) :
    u ∈ (maximal (E := E) (F := F)).domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) := by
  rw [LinearPMap.mem_domain_iff]
  simp_rw [maximal_graph]
  constructor
  · intro h
    exact EuclideanRegularity.laplacian_l2_reverse (memSobolev_zero_iff.mpr ⟨u,rfl⟩)
      (memSobolev_zero_iff.mpr h)
  · intro h
    exact memSobolev_zero_iff.mp (by simpa using h.laplacian)

def poisson : Operator.Map (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) :=
  DistributionRealization.realization volume (besselPotential E F 2)

theorem poisson_graph (u v : Lp F 2 (volume : Measure E)) :
    (u,v) ∈ (poisson (E := E) (F := F)).graph ↔
      besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u)=Lp.toTemperedDistributionCLM F volume 2 v := by
  rw [poisson,DistributionRealization.realization_graph,DistributionRealization.mem_graph]

theorem poisson_domain (u : Lp F 2 (volume : Measure E)) :
    u ∈ (poisson (E := E) (F := F)).domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) :=
  DistributionRealization.realization_domain volume _ u

theorem poisson_closed : (poisson (E := E) (F := F)).IsClosed :=
  DistributionRealization.realization_closed volume _

theorem poisson_dense : Dense ((poisson (E := E) (F := F)).domain : Set (Lp F 2 (volume : Measure E))) := by
  apply DistributionRealization.realization_dense volume _
    (SchwartzMap.fourierMultiplierCLM F (fun x : E ↦ (((1+‖x‖^2)^(2/2 : ℝ) : ℝ) : ℂ)))
  intro f
  exact fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop) f

theorem poisson_inverse_regular (g : Lp F 2 (volume : Measure E)) :
    MemSobolev 2 2 (besselPotential E F (-2) (Lp.toTemperedDistributionCLM F volume 2 g)) := by
  rw [memSobolev_besselPotential_iff]
  norm_num
  exact memSobolev_zero_iff.mpr ⟨g,rfl⟩

theorem solution_exists (g : Lp F 2 (volume : Measure E)) :
    ∃ u : Lp F 2 (volume : Measure E),besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u)=
      Lp.toTemperedDistributionCLM F volume 2 g := by
  obtain ⟨u,hu⟩ := memSobolev_zero_iff.mp ((poisson_inverse_regular g).mono (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨u,?_⟩
  rw [Lp.toTemperedDistributionCLM_apply,← hu]
  simp

theorem solution_unique {g u v : Lp F 2 (volume : Measure E)}
    (hu : besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u)=Lp.toTemperedDistributionCLM F volume 2 g)
    (hv : besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 v)=Lp.toTemperedDistributionCLM F volume 2 g) : u=v := by
  apply DistributionRealization.embedding_injective volume
  have h := congrArg (besselPotential E F (-2)) (hu.trans hv.symm)
  simpa using h

def solution (g : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) := (solution_exists g).choose

theorem solution_spec (g : Lp F 2 (volume : Measure E)) :
    besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 (solution g))=
      Lp.toTemperedDistributionCLM F volume 2 g := (solution_exists g).choose_spec

theorem solution_eq_iff (g u : Lp F 2 (volume : Measure E)) :
    solution g=u ↔ besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u)=
      Lp.toTemperedDistributionCLM F volume 2 g := by
  constructor
  · rintro rfl
    exact solution_spec g
  · exact solution_unique (solution_spec g)

theorem solution_regular {s : ℝ} (g : Lp F 2 (volume : Measure E))
    (hg : MemSobolev s 2 (Lp.toTemperedDistributionCLM F volume 2 g)) :
    MemSobolev (s+2) 2 (Lp.toTemperedDistributionCLM F volume 2 (solution g)) := by
  rw [← solution_spec g,memSobolev_besselPotential_iff] at hg
  simpa [add_comm] using hg

theorem solution_h2 (g : Lp F 2 (volume : Measure E)) :
    MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 (solution g)) := by
  simpa using solution_regular g (memSobolev_zero_iff.mpr ⟨g,rfl⟩)

end ANNS.EuclideanLaplacian
