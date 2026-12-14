module

public import ANNS.ChapterI.HermitianNormComparison

/-! # The actual Hermitian pairing in a bundle trivialization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Bundle
open scoped Bundle

namespace ANNS.HermitianMetric.ContinuousMetric

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℂ F B]
    (g : ContinuousMetric F B)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F B → M)) [MemTrivializationAtlas e]

def coordinateInner (x : e.baseSet) (v w : F) : ℂ :=
  (g.form x).inner (e.symmₗ ℂ x v) (e.symmₗ ℂ x w)

theorem coordinateInner_continuous :
    Continuous (fun z : e.baseSet × (F × F) ↦ g.coordinateInner e z.1 z.2.1 z.2.2) := by
  have h₁ : Continuous (fun z : e.baseSet × (F × F) ↦
      (⟨z.1.val,e.symmₗ ℂ z.1.val z.2.1⟩ : TotalSpace F B)) := by
    have h := e.continuousOn_symm.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd.fst)
      (fun z : e.baseSet × (F × F) ↦ ⟨z.1.property,mem_univ _⟩)
    exact h.congr (fun z ↦ by simp only [Function.comp_apply,e.symmₗ_apply (R := ℂ) z.1.property])
  have h₂ : Continuous (fun z : e.baseSet × (F × F) ↦
      (⟨z.1.val,e.symmₗ ℂ z.1.val z.2.2⟩ : TotalSpace F B)) := by
    have h := e.continuousOn_symm.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd.snd)
      (fun z : e.baseSet × (F × F) ↦ ⟨z.1.property,mem_univ _⟩)
    exact h.congr (fun z ↦ by simp only [Function.comp_apply,e.symmₗ_apply (R := ℂ) z.1.property])
  have hp : Continuous (fun z : e.baseSet × (F × F) ↦
      (⟨z.1.val,(e.symmₗ ℂ z.1.val z.2.1,e.symmₗ ℂ z.1.val z.2.2)⟩ : TotalSpace (F × F) (B ×ᵇ B))) :=
    (FiberBundle.Prod.isInducing_diag F B F B).continuous_iff.mpr (h₁.prodMk h₂)
  exact g.continuous_form.comp hp

end ANNS.HermitianMetric.ContinuousMetric
