module

public import ANNS.ChapterI.OrthogonalRightInverse

/-! # I.8.5. Smooth dependence on both the metric and the surjection -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536


variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]



variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {g : Form F} {b : F →L[ℝ] G}


theorem formula_smooth (hg : Positive g) (hb : Surjective b) :
    ContDiffAt ℝ ∞ (fun z : Form F × (F →L[ℝ] G) ↦ sectionMap z.1 z.2) (g,b) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hi : ContDiffAt ℝ ∞ (fun z : Form F × (F →L[ℝ] G) ↦ z.1.inverse) (g,b) :=
    (hg.invertible.contDiffAt_map_inverse (n:=∞)).comp (g,b) (f:=Prod.fst) contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun z : Form F × (F →L[ℝ] G) ↦ transpose z.2) (g,b) :=
    (ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=F →L[ℝ] G) (F:=Dual G →L[ℝ] Dual F)
      transpose).contDiffAt.comp _ contDiffAt_snd
  have ha : ContDiffAt ℝ ∞ (fun z : Form F × (F →L[ℝ] G) ↦ adj z.1 z.2) (g,b) :=
    hi.clm_comp ht
  have hc : ContDiffAt ℝ ∞ (fun z : Form F × (F →L[ℝ] G) ↦ gram z.1 z.2) (g,b) :=
    contDiffAt_snd.clm_comp ha
  have hd := (gram_invertible hg hb).contDiffAt_map_inverse (n:=∞)
  have he := hd.comp (g,b) hc
  exact ha.clm_comp he

theorem formula_smooth_at {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace X] [ChartedSpace H X] {x : X} {B : X → F →L[ℝ] G} {P : X → Form F}
    (hP : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Form F) ∞ P x)
    (hB : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F →L[ℝ] G) ∞ B x) (hp : Positive (P x)) (hs : Surjective (B x)) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,G →L[ℝ] F) ∞ (fun y ↦ sectionMap (P y) (B y)) x :=
  (formula_smooth hp hs).contMDiffAt.comp x (hP.prodMk_space hB)

end ANNS.OrthogonalSplitting
