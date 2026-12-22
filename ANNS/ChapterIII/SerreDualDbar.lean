module

public import ANNS.ChapterIII.SerreInsertionDbar

/-! # ANNS III.2.132. The signed transpose identity in the complex of bundle currents. -/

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

variable (d : A.Pure n) (hp : p+k = n) (hq : q+(l+1) = n)

theorem partner_dbar (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l) :
    D.dCompact k L l (partnerInsert B D L a k l i η) =
      partnerInsert B D L a k (l+1) i (onTests a.domain .anti η) :=
  testInsert_dbar D L ⟨B.display a,le_top⟩ i (η := η) t

theorem toBundleCurrent_dbar (T : StrongDual ℂ (D.LF k (l+1) L)) :
    P.currentDbar ⊤ p q (toBundleCurrent B D L d hp hq T) =
      (-1:ℂ)^(p+q+1) •
        toBundleCurrent B D L d hp (show q+1+l = n by omega) (T.comp (D.dCompact k L l)) := by
  have h : q+1+l = n := by omega
  apply global_current_ext d hp h
  intro c i η t
  change _ = action c.domain ((-1:ℂ)^(p+q+1) •
    (toBundleCurrent B D L d hp h (T.comp (D.dCompact k L l))).val ⟨c,le_top⟩ i) η
  rw [current_coordinate,action_derivative .anti ((toBundleCurrent B D L d hp hq T).degree c le_top i),
    map_smul,LinearMap.smul_apply,smul_eq_mul,
    toBundleCurrent_action B D L c d hp h _ i t,ContinuousLinearMap.comp_apply,
    partner_dbar B D L c i t]
  exact congrArg ((-1:ℂ)^(p+q+1) * ·)
    (toBundleCurrent_action B D L c d hp hq T i
      (η := onTests c.domain .anti η) (anti_shift _ t))

end ANNS.ChapterIII.SupportDuality
