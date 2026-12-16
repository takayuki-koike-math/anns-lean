module

public import ANNS.ChapterII.LocalDRFiberwise
public import ANNS.ChapterI.BundleOpenTests

/-! # ANNS II.3.65, II.3.73. Fiberwise linear maps on Fréchet sections and both test topologies. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open Bundle Set
open scoped ContDiff Manifold
namespace Fiberwise
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X]
    {r t : ℕ} {F G : X → Type} [∀ x,AddCommGroup (F x)] [∀ x,Module ℂ (F x)]
    [∀ x,TopologicalSpace (F x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) F)]
    [FiberBundle (Fin r → ℂ) F] [VectorBundle ℂ (Fin r → ℂ) F]
    [∀ x,AddCommGroup (G x)] [∀ x,Module ℂ (G x)]
    [∀ x,TopologicalSpace (G x)] [TopologicalSpace (TotalSpace (Fin t → ℂ) G)]
    [FiberBundle (Fin t → ℂ) G] [VectorBundle ℂ (Fin t → ℂ) G]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) F)
    (D : SmoothBundle.CoordinateCover (E := E) (r := t) G)


variable (g : C.compatible →ₗ[ℂ] D.compatible) (θ : ∀ x, F x →L[ℂ] G x)
    (hg : ∀ s x, D.glue (g s) x = θ x (C.glue s x))

def onSmooth : C.compatible →L[ℂ] D.compatible :=
  ⟨g,continuous C D _ (fun x ↦ θ x) (fun x ↦ (θ x).continuous) hg⟩

include hg in
theorem preserves (K : Set X) {s : C.compatible} (hs : s ∈ C.supported K) :
    g s ∈ D.supported K := by
  intro x hx
  exact (hg s x).trans ((congrArg (θ x) (hs x hx)).trans (map_zero _))

def onStage (K : Set X) : C.supported K →L[ℂ] D.supported K :=
  ((onSmooth C D g θ hg).comp (C.supported K).subtypeL).codRestrict (D.supported K)
    (fun s ↦ preserves C D g θ hg K s.property)

def onTestLM (K : CompactExhaustion X) : C.TestSpace K →ₗ[ℂ] D.TestSpace K where
  toFun s := ⟨g s.val,by
    obtain ⟨W,hw,hs⟩ := s.property
    exact ⟨W,hw,preserves C D g θ hg W hs⟩⟩
  map_add' _ _ := Subtype.ext (g.map_add _ _)
  map_smul' _ _ := Subtype.ext (g.map_smul _ _)

def onTests (K : CompactExhaustion X) : C.TestSpace K →L[ℂ] D.TestSpace K where
  toLinearMap := onTestLM C D g θ hg K
  cont := by
    apply (C.testSpace_continuous_iff K (W := D.TestSpace K) (onTestLM C D g θ hg K)).mpr
    intro n
    exact (D.stageInclusion K n).continuous.comp (onStage C D g θ hg (K n)).continuous

def onOpenLM (U : Opens X) : C.OpenTestSpace U →ₗ[ℂ] D.OpenTestSpace U where
  toFun s := ⟨g s.val,by
    obtain ⟨W,hw,hs⟩ := s.property
    exact ⟨W,hw,preserves C D g θ hg W hs⟩⟩
  map_add' _ _ := Subtype.ext (g.map_add _ _)
  map_smul' _ _ := Subtype.ext (g.map_smul _ _)

def onOpenTests (U : Opens X) : C.OpenTestSpace U →L[ℂ] D.OpenTestSpace U where
  toLinearMap := onOpenLM C D g θ hg U
  cont := by
    apply (C.openTest_continuous_iff U (W := D.OpenTestSpace U) (onOpenLM C D g θ hg U)).mpr
    intro K
    exact (D.openStageInclusion U K).continuous.comp (onStage C D g θ hg K.val).continuous

end Fiberwise

end ANNS.ChapterII.LocalDeRham
