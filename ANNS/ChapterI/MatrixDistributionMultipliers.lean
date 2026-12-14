module

public import ANNS.ChapterI.BoundedDistributionMultipliers
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Actual matrix coefficient actions on distributions and L2

Finite matrices of temperate scalar coefficients act on genuine distribution
components. Matrix multiplication and cancellation are proved, and bounded
coefficients preserve actual L2 representatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.MatrixDistribution
open BoundedDistributionMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ι κ η : Type*} [Fintype κ] [Fintype η]

def action (A : E → Matrix ι κ ℂ) : (κ → 𝓢'(E,F)) →L[ℂ] (ι → 𝓢'(E,F)) :=
  ContinuousLinearMap.pi (fun i ↦ ∑ j : κ,
    (smulLeftCLM F (fun x ↦ A x i j)).comp (ContinuousLinearMap.proj j))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem action_apply (A : E → Matrix ι κ ℂ) (u : κ → 𝓢'(E,F)) (i : ι) :
    action A u i=∑ j : κ,smulLeftCLM F (fun x ↦ A x i j) (u j) := by
  simp only [action,ContinuousLinearMap.pi_apply,sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem action_comp (A : E → Matrix ι κ ℂ) (B : E → Matrix κ η ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ j k,(fun x ↦ B x j k).HasTemperateGrowth) (u : η → 𝓢'(E,F)) :
    action A (action B u)=action (fun x ↦ A x*B x) u := by
  funext i
  simp only [action_apply,map_sum,Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hh := smulLeftCLM_sum (F := F) (s := Finset.univ)
    (g := fun j x ↦ A x i j*B x j k) (fun j _ ↦ (hA i j).mul (hB j k))
  rw [hh]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [smulLeftCLM_smulLeftCLM_apply (hB j k) (hA i j)]
  congr 2
  funext x
  exact mul_comm _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem action_one [Fintype ι] [DecidableEq ι] (u : ι → 𝓢'(E,F)) :
    action (fun _ : E ↦ (1 : Matrix ι ι ℂ)) u=u := by
  ext i
  simp only [action_apply,Matrix.one_apply,smulLeftCLM_const]
  simp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem inverse_cancel [Fintype ι] [DecidableEq ι]
    (A B : E → Matrix ι ι ℂ)
    (hA : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hB : ∀ i j,(fun x ↦ B x i j).HasTemperateGrowth)
    (hBA : ∀ x,B x*A x=1) (u : ι → 𝓢'(E,F)) :
    action B (action A u)=u := by
  rw [action_comp B A hB hA]
  simpa only [hBA] using action_one u

def lpAction (A : E → Matrix ι κ ℂ) (hA : ∀ i j,MemLp (fun x ↦ A x i j) ⊤ volume)
    (u : κ → Lp F 2 (volume : Measure E)) (i : ι) : Lp F 2 (volume : Measure E) :=
  ∑ j,lp volume (hA i j) (u j)

theorem lpAction_distribution (A : E → Matrix ι κ ℂ)
    (ht : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hA : ∀ i j,MemLp (fun x ↦ A x i j) ⊤ volume)
    (u : κ → Lp F 2 (volume : Measure E)) (i : ι) :
    Lp.toTemperedDistributionCLM F volume 2 (lpAction A hA u i)=
      action A (fun j ↦ Lp.toTemperedDistributionCLM F volume 2 (u j)) i := by
  simp only [lpAction,map_sum,lp_distribution volume (ht _ _) (hA _ _),action_apply]

theorem sobolev_zero_action (A : E → Matrix ι κ ℂ)
    (ht : ∀ i j,(fun x ↦ A x i j).HasTemperateGrowth)
    (hA : ∀ i j,MemLp (fun x ↦ A x i j) ⊤ volume)
    {u : κ → 𝓢'(E,F)} (hu : ∀ j,MemSobolev 0 2 (u j)) (i : ι) :
    MemSobolev 0 2 (action A u i) := by
  choose v hv using fun j ↦ memSobolev_zero_iff.mp (hu j)
  have he : u=fun j ↦ Lp.toTemperedDistributionCLM F volume 2 (v j) := funext hv
  rw [he,← lpAction_distribution A ht hA v i]
  exact memSobolev_zero_iff.mpr ⟨_,rfl⟩

end ANNS.MatrixDistribution
