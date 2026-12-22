module

public import ANNS.ChapterIII.SerreCutToTest

/-! # ANNS III.2.132. A cutoff applied to a current gives a functional on global forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)
variable (R : P.CurrentForm ⊤ p q)

abbrev partnerChart : Q.Inside ⊤ := ⟨B.display a,le_top⟩

variable (c : Cut (partnerChart B a))

def cutFunctional (k l : ℕ) : StrongDual ℂ (D.Global k l) where
  toLinearMap := (displayPair B D L a R k l).comp
    (sliceTest D L (partnerChart B a) c k l).toLinearMap
  cont := by
    let G := sliceTest D L (partnerChart B a) c k l
    let F : D.Global k l →ₗ[ℂ] carried D L k l (partnerChart B a).val.base :=
      G.toLinearMap.codRestrict _ (slice_carried D L (partnerChart B a) c)
    have hc : Continuous (fun v => D.into k l L (F v).val) :=
      (D.into k l L).continuous.comp G.continuous
    have h (i : Fin r) := component_action_continuous D L (partnerChart B a) F
      ⟨_,c.compact⟩ c.within_base (cutGlobal_fixed D (partnerChart B a) c) hc i
      (R.val ⟨a,le_top⟩ i)
    refine Continuous.congr (continuous_finsetSum Finset.univ fun i _ => h i) ?_
    intro v
    exact (displayPair_eq B D L a R (v := G v) (F v).property).symm

theorem cutFunctional_apply (v : D.Global k l) :
    cutFunctional B D L a R c k l v =
      displayPair B D L a R k l (sliceTest D L (partnerChart B a) c k l v) := rfl

theorem cutFunctional_local {v : D.LF k l L} (h : v ∈ carried D L k l b.base) :
    cutFunctional B D L a R c k l (D.into k l L v) =
      displayPair B D L b R k l (sliceTest D L (partnerChart B a) c k l (D.into k l L v)) :=
  displayPair_overlap B D L a b R (slice_carried D L (partnerChart B a) c _)
    (slice_preserves D L (partnerChart B a) c h)

end ANNS.ChapterIII.SupportDuality
