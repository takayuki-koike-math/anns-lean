module

public import ANNS.ChapterI.EuclideanPoissonSelfAdjoint

/-! # Actual adjoint domain of the vector-valued Euclidean Laplacian

The normalized Poisson graph is an invertible real affine change of the
Laplacian graph. Transporting the actual graph-adjoint identity proves
self-adjointness of the maximal Laplacian itself, with its full H2 domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function MeasureTheory Topology TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.EuclideanLaplacian

def poissonScale : ℂ := ((-(2*Real.pi)^2 : ℝ) : ℂ)⁻¹

theorem poissonScale_ne_zero : poissonScale ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero))

theorem poissonScale_conj : (starRingEnd ℂ) poissonScale=poissonScale := by
  simp only [poissonScale,map_inv₀,Complex.conj_ofReal]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem maximal_poisson_graph (u v : Lp F 2 (volume : Measure E)) :
    (u,v) ∈ (maximal (E := E) (F := F)).graph ↔
      (u,u+poissonScale • v) ∈ (poisson (E := E) (F := F)).graph := by
  rw [maximal_graph,poisson_graph,EuclideanRegularity.bessel_two_laplacian,map_add,map_smul]
  change _ ↔ _+poissonScale • _=_+poissonScale • _
  rw [add_right_inj]
  constructor
  · exact fun h ↦ congrArg (poissonScale • ·) h
  · intro h
    have he := congrArg (fun T : 𝓢'(E,F) ↦ poissonScale⁻¹ • T) h
    simpa only [smul_smul,inv_mul_cancel₀ poissonScale_ne_zero,one_smul] using he

theorem maximal_pairing {u v a b : Lp F 2 (volume : Measure E)}
    (hu : (u,a) ∈ (maximal (E := E) (F := F)).graph)
    (hv : (v,b) ∈ (maximal (E := E) (F := F)).graph) : inner ℂ a v=inner ℂ u b := by
  have h := poisson_pairing ((maximal_poisson_graph u a).mp hu) ((maximal_poisson_graph v b).mp hv)
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,poissonScale_conj] at h
  exact mul_left_cancel₀ poissonScale_ne_zero (add_left_cancel h)

theorem maximal_selfAdjoint : (maximal (E := E) (F := F)).adjoint=maximal (E := E) (F := F) := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (maximal_dense (E := E) (F := F))]
  ext p
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h
    have hp : (p.1,p.1+poissonScale • p.2) ∈ (poisson (E := E) (F := F)).graph.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro a q hq
      have ha := LinearPMap.mem_domain_of_mem_graph hq
      have ham := (maximal_domain a).mpr ((poisson_domain a).mp ha)
      obtain ⟨b,hb⟩ := LinearPMap.mem_domain_iff.mp ham
      have he : q=a+poissonScale • b := (poisson (E := E) (F := F)).mem_graph_snd_inj
        hq ((maximal_poisson_graph a b).mp hb) rfl
      rw [he]
      simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,poissonScale_conj]
      rw [sub_eq_zero.mp (h a b hb),sub_self]
    have he : (poisson (E := E) (F := F)).graph.adjoint=(poisson (E := E) (F := F)).graph := by
      rw [← LinearPMap.adjoint_graph_eq_graph_adjoint (poisson_dense (E := E) (F := F)),poisson_selfAdjoint]
    rw [he] at hp
    exact (maximal_poisson_graph p.1 p.2).mpr hp
  · intro h a b hab
    exact sub_eq_zero.mpr (maximal_pairing hab h)

theorem maximal_adjoint_domain (u : Lp F 2 (volume : Measure E)) :
    u ∈ (maximal (E := E) (F := F)).adjoint.domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) := by
  rw [maximal_selfAdjoint,maximal_domain]

end ANNS.EuclideanLaplacian
