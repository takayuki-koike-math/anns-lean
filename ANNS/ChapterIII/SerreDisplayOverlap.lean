module

public import ANNS.ChapterIII.SerreDisplayPair

/-! # ANNS III.2.132. Independence of the display and local vanishing of the functional -/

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

theorem displayPair_le (h : a.base ≤ b.base) {v : D.LF k l L}
    (hv : v ∈ carried D L k l a.base) :
    displayPair B D L b R k l v = displayPair B D L a R k l v := by
  apply agree_on_display B D L a R _ _ hv
  intro i η t
  rw [partner_send B D L a b h i t,map_sum,R.change a b le_top le_top h,
    a.transformCurrent_action]
  exact Finset.sum_congr rfl fun j _ =>
    displayPair_insert B D L b R j (send_type a b h i j t)

theorem displayPair_overlap {v : D.LF k l L}
    (ha : v ∈ carried D L k l a.base) (hb : v ∈ carried D L k l b.base) :
    displayPair B D L a R k l v = displayPair B D L b R k l v := by
  have h : v ∈ carried D L k l (a.cut b.base).base := carried_inf D L ha hb
  exact (displayPair_le B D L _ a R (a.cut_le b.base) h).trans
    (displayPair_le B D L _ b R (a.cut_in b.base) h).symm

theorem displayPair_zero_of_restrict {U : Opens X}
    (h : P.restrictCurrent p q (show U ≤ ⊤ from le_top) R = 0)
    {v : D.LF k l L} (ha : v ∈ carried D L k l a.base) (hu : v ∈ carried D L k l U) :
    displayPair B D L a R k l v = 0 := by
  let c := a.cut U
  have hc : v ∈ carried D L k l c.base := carried_inf D L ha hu
  rw [displayPair_le B D L c a R (a.cut_le U) hc,displayPair_eq B D L c R hc]
  have e : R.val ⟨c,le_top⟩ = 0 :=
    congrArg (fun S : P.CurrentForm U p q => S.val ⟨c,a.cut_in U⟩) h
  simp only [e,Pi.zero_apply,map_zero,LinearMap.zero_apply,Finset.sum_const_zero]

theorem chart_pair_of_current (T : StrongDual ℂ (D.LF k l L)) (d : A.Pure n)
    (hp : p+k = n) (hq : q+l = n) (e : toBundleCurrent B D L d hp hq T = R)
    {v : D.LF k l L} (ha : v ∈ carried D L k l a.base) :
    T v = displayPair B D L a R k l v :=
  agree_on_display B D L a R T.toLinearMap ((toBundleCurrent_eq_iff B D L d hp hq T R).mp e a) ha

end ANNS.ChapterIII.SupportDuality
