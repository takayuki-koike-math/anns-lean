module

public import ANNS.ChapterIII.SerreCoefficientCurrent

/-! # ANNS III.2.132. The map from the dual of tests to global bundle currents. -/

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

variable (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

/-- The canonical map from the complex dual of compact tests to bundle-valued currents. -/
def toBundleCurrent :
    StrongDual ℂ (D.LF k l L) →ₗ[ℂ] P.CurrentForm ⊤ p q where
  toFun := coefficientCurrent B D L d hp hq
  map_add' T R := by
    apply global_current_ext d hp hq
    intro c i η t
    change _ = action c.domain ((coefficientCurrent B D L d hp hq T).val ⟨c,le_top⟩ i +
      (coefficientCurrent B D L d hp hq R).val ⟨c,le_top⟩ i) η
    rw [map_add,LinearMap.add_apply,coefficientCurrent_action B D L c d hp hq _ i t,
      coefficientCurrent_action B D L c d hp hq T i t,coefficientCurrent_action B D L c d hp hq R i t]
    rfl
  map_smul' z T := by
    apply global_current_ext d hp hq
    intro c i η t
    change _ = action c.domain (z • (coefficientCurrent B D L d hp hq T).val ⟨c,le_top⟩ i) η
    rw [map_smul,LinearMap.smul_apply,coefficientCurrent_action B D L c d hp hq _ i t,
      coefficientCurrent_action B D L c d hp hq T i t]
    rfl

theorem toBundleCurrent_action (T : StrongDual ℂ (D.LF k l L))
    (i : Fin r) {η : Tests a.domain} (t : η ∈ forms (Test a.domain) a.dim k l) :
    action a.domain ((toBundleCurrent B D L d hp hq T).val ⟨a,le_top⟩ i) η =
      T (partnerInsert B D L a k l i η) :=
  coefficientCurrent_action B D L a d hp hq T i t

theorem toBundleCurrent_eq_iff (T : StrongDual ℂ (D.LF k l L)) (R : P.CurrentForm ⊤ p q) :
    toBundleCurrent B D L d hp hq T = R ↔
      ∀ c : P.Display, ∀ i : Fin r, ∀ η ∈ forms (Test c.domain) c.dim k l,
        T (partnerInsert B D L c k l i η) = action c.domain (R.val ⟨c,le_top⟩ i) η := by
  constructor
  · rintro rfl c i η t
    exact (toBundleCurrent_action B D L c d hp hq T i t).symm
  intro e
  exact global_current_ext d hp hq fun c i _ t =>
    (toBundleCurrent_action B D L c d hp hq T i t).trans (e c i _ t)

end ANNS.ChapterIII.SupportDuality
