module

public import ANNS.ChapterIII.SerreActionLF

/-! # ANNS III.2.132. Bundle currents are the continuous dual of complementary LF forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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
variable [SigmaCompactSpace X] (d : A.Pure n)

include B d in
theorem lf_ext_carried {F G : D.LF k l L →ₗ[ℂ] ℂ}
    (h : ∀ c : P.Display, ∀ v ∈ carried D L k l c.base, F v = G v) :
    F = G := by
  apply LinearMap.ext
  intro v
  obtain ⟨K,hK⟩ := v.property
  let S := partitionFor B d K
  have e := S.collect_fixed D L (partition_total B d K) (v := v) hK
  rw [S.collect_eq] at e
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h (S.chart i) _ (S.piece_carried D L i _)

theorem currentOnLF_insert (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l) :
    currentOnLF B D L R d k l (partnerInsert B D L a k l i η) =
      action a.domain (R.val ⟨a,le_top⟩ i) η :=
  (currentOnLF_local B D L a R d (v := partnerInsert B D L a k l i η)
    (insertion_mem_carried D L (partnerChart B a) k l i η)).trans
      (displayPair_insert B D L a R i t)

variable (hp : p+k = n) (hq : q+l = n)

theorem toBundleCurrent_right :
    toBundleCurrent B D L d hp hq (currentOnLF B D L R d k l) = R :=
  (toBundleCurrent_eq_iff B D L d hp hq _ R).mpr fun c i _ t =>
    currentOnLF_insert B D L c R d i t

theorem toBundleCurrent_left (T : StrongDual ℂ (D.LF k l L)) :
    currentOnLF B D L (toBundleCurrent B D L d hp hq T) d k l = T := by
  let R' := toBundleCurrent B D L d hp hq T
  have e : (currentOnLF B D L R' d k l).toLinearMap = T.toLinearMap :=
    lf_ext_carried B D L d fun c _ h =>
      (currentOnLF_local B D L c R' d h).trans
        (chart_pair_of_current B D L c R' T d hp hq rfl h).symm
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun e v

/-- The actual comparison of cochains, with the strong dual on the left. -/
def lfCurrentEquiv : StrongDual ℂ (D.LF k l L) ≃ₗ[ℂ] P.CurrentForm ⊤ p q where
  toLinearMap := toBundleCurrent B D L d hp hq
  invFun R' := currentOnLF B D L R' d k l
  left_inv := toBundleCurrent_left B D L d hp hq
  right_inv R' := toBundleCurrent_right B D L R' d hp hq

theorem toBundleCurrent_bijective :
    Bijective (toBundleCurrent B D L d hp hq) :=
  (lfCurrentEquiv B D L d hp hq).bijective

end ANNS.ChapterIII.SupportDuality
