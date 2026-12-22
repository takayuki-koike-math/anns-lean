module

public import ANNS.ChapterIII.SerreDualDbar

/-! # ANNS III.2.132. The transpose on global forms and independence of the exhaustion. -/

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

/-- Restrict a functional to compactly supported forms, retaining the strong topology. -/
def testRestriction (k l : ℕ) : StrongDual ℂ (D.Global k l) →L[ℂ] StrongDual ℂ (D.LF k l L) :=
  ContinuousLinearMap.precomp ℂ (D.into k l L)

theorem testRestriction_dbar (T : StrongDual ℂ (D.Global k (l+1))) :
    testRestriction D L k l (T.comp (D.differential k l)) =
      (testRestriction D L k (l+1) T).comp (D.dCompact k L l) := rfl

variable (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

def fromGlobalDual : StrongDual ℂ (D.Global k l) →ₗ[ℂ] P.CurrentForm ⊤ p q :=
  (toBundleCurrent B D L d hp hq).comp (testRestriction D L k l).toLinearMap

theorem fromGlobalDual_action (T : StrongDual ℂ (D.Global k l)) (i : Fin r)
    {η : Tests a.domain} (t : η ∈ forms (Test a.domain) a.dim k l) :
    action a.domain ((fromGlobalDual B D L d hp hq T).val ⟨a,le_top⟩ i) η =
      T (D.into k l L (partnerInsert B D L a k l i η)) :=
  toBundleCurrent_action B D L a d hp hq _ i t

theorem fromGlobalDual_dbar (hq' : q+(l+1) = n)
    (T : StrongDual ℂ (D.Global k (l+1))) :
    P.currentDbar ⊤ p q (fromGlobalDual B D L d hp hq' T) =
      (-1:ℂ)^(p+q+1) • fromGlobalDual B D L d hp (show q+1+l = n from
        (Nat.add_right_comm q 1 l).trans ((Nat.add_assoc q l 1).trans hq'))
        (T.comp (D.differential k l)) :=
  toBundleCurrent_dbar B D L d hp hq' (testRestriction D L k (l+1) T)

theorem fromGlobalDual_independent (M : CompactExhaustion X) (T : StrongDual ℂ (D.Global k l)) :
    fromGlobalDual B D L d hp hq T = fromGlobalDual B D M d hp hq T := by
  apply global_current_ext d hp hq
  intro c i η t
  rw [fromGlobalDual_action B D L c d hp hq T i t,
    fromGlobalDual_action B D M c d hp hq T i t]
  rfl

end ANNS.ChapterIII.SupportDuality


