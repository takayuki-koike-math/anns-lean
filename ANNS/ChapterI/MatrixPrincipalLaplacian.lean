module

public import ANNS.ChapterI.MatrixDistributionMultipliers
public import ANNS.ChapterI.EmbeddedDistributionOperators

/-! # Variable matrix principal factors: exact maximal L2 domain

For P u=A(x) Delta u+C(x) u, bounded temperate matrix coefficients and a
bounded temperate inverse of A give the actual maximal domain H2 in every
component. Principal matrix coupling and arbitrary finite rank are allowed.
Arbitrary elliptic symbols and global bundle patching remain separate work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.MatrixPrincipalLaplacian
open MatrixDistribution

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι]

def laplacian : (ι → 𝓢'(E,F)) →L[ℂ] (ι → 𝓢'(E,F)) :=
  ContinuousLinearMap.pi (fun i ↦
    (LineDeriv.laplacianCLM ℂ E 𝓢'(E,F)).comp (ContinuousLinearMap.proj i))

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [Fintype ι] [DecidableEq ι] in
theorem laplacian_apply (u : ι → 𝓢'(E,F)) (i : ι) : laplacian u i=Δ (u i) := by
  simp only [laplacian,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,TemperedDistribution.laplacianCLM_apply]

def distributionOperator (A C : E → Matrix ι ι ℂ) :
    (ι → 𝓢'(E,F)) →L[ℂ] (ι → 𝓢'(E,F)) :=
  (action A).comp laplacian+action C

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [DecidableEq ι] in
theorem distributionOperator_apply (A C : E → Matrix ι ι ℂ) (u : ι → 𝓢'(E,F)) :
    distributionOperator A C u=action A (fun i ↦ Δ (u i))+action C u := by
  simp only [distributionOperator,add_apply,ContinuousLinearMap.comp_apply]
  rw [show laplacian u=(fun i ↦ Δ (u i)) from funext (laplacian_apply u)]

theorem reverse_regular (A B C : E → Matrix ι ι ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hC : ∀ i j,(fun x ↦ C x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    {u : ι → 𝓢'(E,F)} (hu : ∀ i,MemSobolev 0 2 (u i))
    (hP : ∀ i,MemSobolev 0 2 (distributionOperator A C u i)) (i : ι) :
    MemSobolev 2 2 (u i) := by
  have haΔ (j : ι) : MemSobolev 0 2 (action A (fun k ↦ Δ (u k)) j) := by
    have h := (hP j).sub (sobolev_zero_action C hC hc hu j)
    simpa only [distributionOperator_apply,Pi.add_apply,add_sub_cancel_right] using h
  have hh := sobolev_zero_action B hB hb haΔ i
  rw [MatrixDistribution.inverse_cancel A B hA hB hBA] at hh
  exact EuclideanRegularity.laplacian_l2_reverse (hu i) hh

def embedding : (ι → Lp F 2 (volume : Measure E)) →L[ℂ] (ι → 𝓢'(E,F)) :=
  ContinuousLinearMap.pi (fun i ↦
    (Lp.toTemperedDistributionCLM F volume 2).comp (ContinuousLinearMap.proj i))

omit [Fintype ι] [DecidableEq ι] in
theorem embedding_apply (u : ι → Lp F 2 (volume : Measure E)) (i : ι) :
    embedding u i=Lp.toTemperedDistributionCLM F volume 2 (u i) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem embedding_injective : Injective (embedding (E := E) (F := F) (ι := ι)) := by
  intro u v h
  funext i
  exact DistributionRealization.embedding_injective volume (congrFun h i)

def maximal (A C : E → Matrix ι ι ℂ) :
    Operator.Map (ι → Lp F 2 (volume : Measure E)) (ι → Lp F 2 (volume : Measure E)) :=
  EmbeddedOperator.realization embedding (distributionOperator A C)

omit [DecidableEq ι] in
theorem maximal_graph (A C : E → Matrix ι ι ℂ) (u v : ι → Lp F 2 (volume : Measure E)) :
    (u,v) ∈ (maximal A C).graph ↔ distributionOperator A C (embedding u)=embedding v := by
  rw [maximal,EmbeddedOperator.realization_graph _ _ embedding_injective,EmbeddedOperator.mem_graph]

omit [DecidableEq ι] in
theorem maximal_closed (A C : E → Matrix ι ι ℂ) : (maximal (F := F) A C).IsClosed :=
  EmbeddedOperator.realization_closed _ _ embedding_injective

theorem maximal_domain (A B C : E → Matrix ι ι ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hC : ∀ i j,(fun x ↦ C x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1)
    (ha : ∀ i j,MemLp (fun x ↦ A x i j) ⊤ volume)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    (u : ι → Lp F 2 (volume : Measure E)) :
    u ∈ (maximal A C).domain ↔ ∀ i,MemSobolev 2 2 (embedding u i) := by
  rw [maximal,EmbeddedOperator.realization_domain _ _ embedding_injective]
  constructor
  · rintro ⟨v,hv⟩ i
    exact reverse_regular A B C hA hB hC hBA hb hc
      (fun j ↦ memSobolev_zero_iff.mpr ⟨u j,rfl⟩)
      (fun j ↦ memSobolev_zero_iff.mpr ⟨v j,congrFun hv j⟩) i
  · intro hu
    have hh (i : ι) : MemSobolev 0 2 (distributionOperator A C (embedding u) i) := by
      rw [distributionOperator_apply,Pi.add_apply]
      exact (sobolev_zero_action A hA ha (fun j ↦ by simpa using (hu j).laplacian) i).add
        (sobolev_zero_action C hC hc (fun j ↦ (hu j).mono (by norm_num)) i)
    choose v hv using fun i ↦ memSobolev_zero_iff.mp (hh i)
    exact ⟨v,funext hv⟩

end ANNS.MatrixPrincipalLaplacian
