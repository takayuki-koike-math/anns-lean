module

public import ANNS.ChapterIII.SerrePartnerColumn
public import ANNS.ChapterIII.BundleCurrentForms

/-! # ANNS III.2.132. Compatibility of the distributional columns over all displays. -/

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

include d hp hq in
theorem partnerColumn_change (T : StrongDual ℂ (D.LF k l L)) (h : a.base ≤ b.base) :
    partnerColumn B D L a T = a.transformCurrent b h (partnerColumn B D L b T) := by
  funext i
  apply display_current_ext a d hp hq (partnerColumn_type B D L a T d hp hq i)
    (a.transformCurrent_degree b h (partnerColumn_type B D L b T d hp hq) i)
  intro η t
  rw [a.transformCurrent_action,partnerColumn_action B D L a T i t,
    partner_send B D L a b h i t,map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (partnerColumn_action B D L b T j (send_type a b h i j t)).symm

omit [T2Space X] in
include d hp hq in
theorem global_current_ext {S T : P.CurrentForm ⊤ p q}
    (h : ∀ a : P.Display, ∀ i : Fin r, ∀ η ∈ forms (Test a.domain) a.dim k l,
      action a.domain (S.val ⟨a,le_top⟩ i) η = action a.domain (T.val ⟨a,le_top⟩ i) η) :
    S = T := by
  apply CurrentForm.ext
  intro c hc i
  exact display_current_ext c d hp hq (S.degree c hc i) (T.degree c hc i) (h c i)

def coefficientCurrent (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)
    (T : StrongDual ℂ (D.LF k l L)) : P.CurrentForm ⊤ p q :=
  ⟨fun c => partnerColumn B D L c.val T,
    fun u v _ _ => partnerColumn_change B D L u v d hp hq T,
    fun c _ => partnerColumn_type B D L c T d hp hq⟩

theorem coefficientCurrent_action (T : StrongDual ℂ (D.LF k l L))
    (i : Fin r) {η : Tests a.domain} (t : η ∈ forms (Test a.domain) a.dim k l) :
    action a.domain ((coefficientCurrent B D L d hp hq T).val ⟨a,le_top⟩ i) η =
      T (partnerInsert B D L a k l i η) :=
  partnerColumn_action B D L a T i t

end ANNS.ChapterIII.SupportDuality
