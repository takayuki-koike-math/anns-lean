module

public import ANNS.ChapterIII.HolomorphicExtension

/-! # Complexifying real analytic equations with a distinguished last coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Filter
open scoped Topology
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open Gradient.Complexification

variable {k : ℕ}

def incl (y : Fin k → ℝ) : Fin k → ℂ := fun j => y j

def inclL (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℂ) := includeReal k

theorem inclL_apply (y : Fin k → ℝ) : inclL k y = incl y := rfl

theorem incl_zero (k : ℕ) : incl (0 : Fin k → ℝ) = 0 := map_zero (inclL k)

variable (𝕜 : Type) [NontriviallyNormedField 𝕜]

/-- Adjoin the scalar variable in the final slot, over either scalar field. -/
def appendL (k : ℕ) : ((Fin k → 𝕜) × 𝕜) →L[𝕜] (Fin (k+1) → 𝕜) :=
  ContinuousLinearMap.pi fun j =>
    Fin.lastCases (motive := fun _ => ((Fin k → 𝕜) × 𝕜) →L[𝕜] 𝕜)
      (ContinuousLinearMap.snd 𝕜 (Fin k → 𝕜) 𝕜)
      (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst 𝕜 (Fin k → 𝕜) 𝕜)) j

theorem appendL_cast (x : (Fin k → 𝕜) × 𝕜) (j : Fin k) :
    appendL 𝕜 k x j.castSucc = x.1 j := by simp [appendL]

theorem appendL_last (x : (Fin k → 𝕜) × 𝕜) :
    appendL 𝕜 k x (Fin.last k) = x.2 := by simp [appendL]

theorem append_incl (x : (Fin k → ℝ) × ℝ) :
    appendL ℂ k (incl x.1, (x.2 : ℂ)) = includeReal (k+1) (appendL ℝ k x) := by
  funext i
  rw [includeReal_apply]
  induction i using Fin.lastCases
  · rw [appendL_last,appendL_last]
  · simp only [appendL_cast,incl]

theorem complexify {f : (Fin k → ℝ) × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ F : (Fin k → ℂ) × ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ x in 𝓝 (0 : (Fin k → ℝ) × ℝ), F (incl x.1, (x.2 : ℂ)) = (f x : ℂ) := by
  let front : (Fin (k+1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin k => ContinuousLinearMap.proj j.castSucc
  let split : (Fin (k+1) → ℝ) →L[ℝ] ((Fin k → ℝ) × ℝ) :=
    front.prod (ContinuousLinearMap.proj (Fin.last k))
  have hs (x : (Fin k → ℝ) × ℝ) : split (appendL ℝ k x) = x :=
    Prod.ext (funext (appendL_cast ℝ x)) (appendL_last ℝ x)
  have hg : AnalyticAt ℝ (f ∘ split) 0 := hf.comp_of_eq (split.analyticAt 0) (map_zero split)
  obtain ⟨G,hG,he⟩ := Gradient.Complexification.extend hg
  rw [map_zero] at hG
  refine ⟨G ∘ appendL ℂ k,hG.comp_of_eq ((appendL ℂ k).analyticAt 0) (map_zero _),?_⟩
  have ht : Tendsto (appendL ℝ k) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,map_zero] using (appendL ℝ k).continuous.continuousAt (x := 0)
  filter_upwards [ht.eventually he] with x hx
  rw [Function.comp_apply,append_incl,hx,Function.comp_apply,hs]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
