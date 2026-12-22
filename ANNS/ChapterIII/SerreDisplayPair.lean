module

public import ANNS.ChapterIII.SerreChartRecovery

/-! # ANNS III.2.132. Evaluating a current on sections supported inside one display -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
open Hodge Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)
variable (R : P.CurrentForm ⊤ p q)

def displayAction (k l : ℕ) : carried D L k l a.base →ₗ[ℂ] ℂ :=
  ∑ i : Fin r, (action a.domain (R.val ⟨a,le_top⟩ i)).comp
    (component D L ⟨B.display a,le_top⟩ k l i)

/-- Algebraic extension for evaluating finite sums. Only its restriction to tests
carried by this display enters the construction of the global functional. -/
def displayPair (k l : ℕ) : D.LF k l L →ₗ[ℂ] ℂ :=
  (displayAction B D L a R k l).exists_extend.choose

theorem displayPair_eq {v : D.LF k l L} (hv : v ∈ carried D L k l a.base) :
    displayPair B D L a R k l v =
      ∑ i, action a.domain (R.val ⟨a,le_top⟩ i)
        (component D L ⟨B.display a,le_top⟩ k l i ⟨v,hv⟩) := by
  change ((displayPair B D L a R k l).comp (carried D L k l a.base).subtype) ⟨v,hv⟩ = _
  rw [displayPair,(displayAction B D L a R k l).exists_extend.choose_spec]
  simp only [displayAction,LinearMap.sum_apply,LinearMap.comp_apply]
  rfl

theorem displayPair_insert (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l) :
    displayPair B D L a R k l (partnerInsert B D L a k l i η) =
      action a.domain (R.val ⟨a,le_top⟩ i) η := by
  let c : Q.Inside ⊤ := ⟨B.display a,le_top⟩
  refine (displayPair_eq B D L a R (v := testInsert D L c k l i η)
    (insertion_mem_carried D L c k l i η)).trans ?_
  change ∑ j, action a.domain (R.val ⟨a,le_top⟩ j)
    (component D L c k l j ⟨testInsert D L c k l i η,insertion_mem_carried D L c k l i η⟩) = _
  rw [Finset.sum_eq_single i]
  · rw [component_insert D L c i (η := η) t,ite_eq_left rfl]
  · intro j _ h
    rw [component_insert D L c i (η := η) t,ite_eq_right h,map_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem agree_on_display (T : D.LF k l L →ₗ[ℂ] ℂ)
    (h : ∀ i : Fin r, ∀ η ∈ forms (Test a.domain) a.dim k l,
      T (partnerInsert B D L a k l i η) = action a.domain (R.val ⟨a,le_top⟩ i) η)
    {v : D.LF k l L} (hv : v ∈ carried D L k l a.base) :
    T v = displayPair B D L a R k l v := by
  let u : carried D L k l (B.display a).base := ⟨v,hv⟩
  rw [displayPair_eq B D L a R hv]
  calc
    T v = T (∑ i, partnerInsert B D L a k l i
        (component D L ⟨B.display a,le_top⟩ k l i u)) :=
      congrArg T (component_sum D L ⟨B.display a,le_top⟩ u).symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        h i _ (component_type D L ⟨B.display a,le_top⟩ u i)

end ANNS.ChapterIII.SupportDuality

