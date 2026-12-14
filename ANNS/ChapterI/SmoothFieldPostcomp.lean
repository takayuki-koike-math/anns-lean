module

public import ANNS.ChapterI.SmoothFieldCalculus
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Continuous linear postcomposition of all smooth fields -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff

namespace ANNS.SmoothFields

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G] (L : F →L[ℂ] G)

def postcompLM : Space E F →ₗ[ℂ] Space E G where
  toFun f := ofContDiff E G (L ∘ f.val) ((L.restrictScalars ℝ).contDiff.comp (smooth E F f))
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact L.map_add (f.val x) (g.val x)
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact L.map_smul c (f.val x)

def postcompCLM : Space E F →L[ℂ] Space E G where
  toLinearMap := postcompLM E L
  cont := by
    apply (continuous_iff E G _).mpr
    constructor
    · exact (show Continuous (ContinuousMap.comp (⟨L,L.continuous⟩ : C(F,G))) from
        ContinuousMap.continuous_postcomp _).comp (valueCLM E F).continuous
    · intro m
      let T := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) F G)
        (L.restrictScalars ℝ)
      let R : C(E [×m]→L[ℝ] F,E [×m]→L[ℝ] G) := ⟨T,T.continuous⟩
      have hc := R.continuous_postcomp.comp (jetCLM E F m).continuous
      apply hc.congr
      intro f
      apply ContinuousMap.ext
      intro x
      exact ((L.restrictScalars ℝ).iteratedFDeriv_comp_left
        (smooth E F f).contDiffAt (i := m) (by simp)).symm

theorem postcompCLM_apply (f : Space E F) (x : E) : (postcompCLM E L f).val x=L (f.val x) := rfl

end ANNS.SmoothFields
