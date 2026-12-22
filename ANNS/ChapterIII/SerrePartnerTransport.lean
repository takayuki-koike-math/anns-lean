module

public import ANNS.ChapterIII.SerrePartnerInsert

/-! # ANNS III.2.132. The insertion respects the transition on current tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2650000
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

theorem partner_send (h : a.base ≤ b.base) (i : Fin r)
    {η : Tests a.domain} (t : η ∈ forms (Test a.domain) a.dim k l) :
    partnerInsert B D L a k l i η =
      ∑ j, partnerInsert B D L b k l j (a.send b h i j η) := by
  apply atLF_ext_inside D L ⟨B.display b,le_top⟩
  · intro x hx j
    change atLF D L k l (B.display b) x j _ = atLF D L k l (B.display b) x j _
    rw [map_sum,Finset.sum_eq_single j]
    · rw [partner_here B D L b j (send_type a b h i j t) hx,ite_eq_left rfl]
      by_cases ha : x ∈ a.base
      · rw [partner_changed B D L a b i t ha hx,a.send_eq b h i j η ha]
      rw [a.send_out b h i j η hx ha]
      exact testInsert_outside D L ⟨B.display a,le_top⟩ i η k l (B.display b) hx ha j
    · intro w _ hw
      rw [partner_here B D L b w (send_type a b h i w t) hx,ite_eq_right (Ne.symm hw)]
    · exact fun z => (z (Finset.mem_univ _)).elim
  · intro c x hx hn j
    rw [map_sum,Finset.sum_eq_zero]
    · exact testInsert_outside D L ⟨B.display a,le_top⟩ i η k l c hx (fun z => hn (h z)) j
    · intro w _
      exact testInsert_outside D L ⟨B.display b,le_top⟩ w _ k l c hx hn j

end ANNS.ChapterIII.SupportDuality
