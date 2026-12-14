module

public import ANNS.ChapterI.MatrixPrincipalLaplacian
public import ANNS.ChapterI.VariableLaplacianEstimate

/-! # I.8.29: a proved H2 estimate for variable matrix principal factors

Every component of the maximal graph has an explicit Bessel H2
representative. The bound uses the actual L-infinity norms of the entries
of the inverse principal matrix and the zero-order matrix.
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

def laplacianOutput (B C : E → Matrix ι ι ℂ)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    (u v : ι → Lp F 2 (volume : Measure E)) : ι → Lp F 2 (volume : Measure E) :=
  lpAction B hb (v-lpAction C hc u)

theorem laplacianOutput_distribution (A B C : E → Matrix ι ι ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hC : ∀ i j,(fun x ↦ C x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    {u v : ι → Lp F 2 (volume : Measure E)} (hP : (u,v) ∈ (maximal A C).graph) :
    embedding (laplacianOutput B C hb hc u v)=fun i ↦ Δ (embedding u i) := by
  have h := (maximal_graph A C u v).mp hP
  rw [distributionOperator_apply] at h
  have he : embedding (laplacianOutput B C hb hc u v)=
      action B (embedding v-action C (embedding u)) := by
    funext i
    simp only [embedding_apply,laplacianOutput,lpAction_distribution B hB hb]
    apply congrArg (fun w : ι → 𝓢'(E,F) ↦ action B w i)
    funext j
    simp only [Pi.sub_apply,map_sub,lpAction_distribution C hC hc,embedding_apply]
    rfl
  rw [he,← eq_sub_of_add_eq h,MatrixDistribution.inverse_cancel A B hA hB hBA]

def h2Representative (B C : E → Matrix ι ι ℂ)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    (u v : ι → Lp F 2 (volume : Measure E)) (i : ι) : BesselPotentialSpace E F 2 2 :=
  BesselPotentialSpace.ofLp 2
    (u i+VariableScalarLaplacian.normalization • laplacianOutput B C hb hc u v i)

theorem h2Representative_distribution (A B C : E → Matrix ι ι ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hC : ∀ i j,(fun x ↦ C x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    {u v : ι → Lp F 2 (volume : Measure E)} (hP : (u,v) ∈ (maximal A C).graph) (i : ι) :
    (h2Representative B C hb hc u v i).toDistr=embedding u i := by
  have he : Lp.toTemperedDistributionCLM F volume 2
      (u i+VariableScalarLaplacian.normalization • laplacianOutput B C hb hc u v i)=
      besselPotential E F 2 (embedding u i) := by
    rw [map_add,map_smul]
    rw [show Lp.toTemperedDistributionCLM F volume 2 (laplacianOutput B C hb hc u v i)=
      Δ (embedding u i) from congrFun (laplacianOutput_distribution A B C hA hB hC hBA hb hc hP) i]
    rw [EuclideanRegularity.bessel_two_laplacian]
    rfl
  rw [h2Representative,BesselPotentialSpace.toDistr_ofLp]
  change besselPotential E F (-2) (Lp.toTemperedDistributionCLM F volume 2
    (u i+VariableScalarLaplacian.normalization • laplacianOutput B C hb hc u v i))=_
  rw [he]
  simp

omit [CompleteSpace F] [DecidableEq ι] in
theorem lpAction_norm (A : E → Matrix ι ι ℂ)
    (hA : ∀ i j,MemLp (fun x ↦ A x i j) ⊤ volume)
    (u : ι → Lp F 2 (volume : Measure E)) (i : ι) :
    ‖lpAction A hA u i‖ ≤ ∑ j,‖(hA i j).toLp (fun x ↦ A x i j)‖*‖u j‖ := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun j _ ↦ Lp.norm_smul_le _ _)

omit [CompleteSpace F] [DecidableEq ι] in
theorem laplacianOutput_norm (B C : E → Matrix ι ι ℂ)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    (u v : ι → Lp F 2 (volume : Measure E)) (i : ι) :
    ‖laplacianOutput B C hb hc u v i‖ ≤
      ∑ j,‖(hb i j).toLp (fun x ↦ B x i j)‖*
        (‖v j‖+∑ k,‖(hc j k).toLp (fun x ↦ C x j k)‖*‖u k‖) := by
  apply (lpAction_norm B hb (v-lpAction C hc u) i).trans
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (lpAction_norm C hc u j))

omit [DecidableEq ι] in
theorem h2Representative_norm (B C : E → Matrix ι ι ℂ)
    (hb : ∀ i j,MemLp (fun x ↦ B x i j) ⊤ volume)
    (hc : ∀ i j,MemLp (fun x ↦ C x i j) ⊤ volume)
    (u v : ι → Lp F 2 (volume : Measure E)) (i : ι) :
    ‖h2Representative B C hb hc u v i‖ ≤ ‖u i‖+
      ‖VariableScalarLaplacian.normalization‖*
        ∑ j,‖(hb i j).toLp (fun x ↦ B x i j)‖*
          (‖v j‖+∑ k,‖(hc j k).toLp (fun x ↦ C x j k)‖*‖u k‖) := by
  rw [← BesselPotentialSpace.norm_toLp_eq,h2Representative,BesselPotentialSpace.toLp_ofLp]
  calc
    _ ≤ ‖u i‖+‖VariableScalarLaplacian.normalization • laplacianOutput B C hb hc u v i‖ :=
      norm_add_le _ _
    _ = ‖u i‖+‖VariableScalarLaplacian.normalization‖*‖laplacianOutput B C hb hc u v i‖ := by
      rw [norm_smul]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (laplacianOutput_norm B C hb hc u v i) (norm_nonneg _))

end ANNS.MatrixPrincipalLaplacian
