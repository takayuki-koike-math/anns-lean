module

public import ANNS.ChapterIII.SerreSupportIndependence

/-! # ANNS III.2.132. Chart and exhaustion invariance of the distributional action -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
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
open Dolbeault DolbeaultQuotient ANNS.NonnegativeCohomology
section
variable [SigmaCompactSpace X] (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

variable (D' : Cover Q) (M : CompactExhaustion X)

omit [SigmaCompactSpace X] in
theorem insertion_change (i : Fin r) (η : Tests a.domain) :
    D.changeLF k l L D' M (partnerInsert B D L a k l i η) =
      partnerInsert B D' M a k l i η := by
  apply (show Injective (D'.into k l M) from Subtype.val_injective)
  rfl

omit [SigmaCompactSpace X] in
theorem toBundleCurrent_change (T : StrongDual ℂ (D'.LF k l M)) :
    toBundleCurrent B D L d hp hq
      (T.comp (D.changeLF k l L D' M).toContinuousLinearMap) =
    toBundleCurrent B D' M d hp hq T := by
  apply global_current_ext d hp hq
  intro c i η t
  rw [toBundleCurrent_action B D L c d hp hq _ i t,
    toBundleCurrent_action B D' M c d hp hq T i t]
  exact congrArg T (insertion_change B D L c D' M i η)

include hp hq in
theorem currentOnLF_change (T : P.CurrentForm ⊤ p q) (v : D.LF k l L) :
    currentOnLF B D' M T d k l (D.changeLF k l L D' M v) = currentOnLF B D L T d k l v := by
  have e : (currentOnLF B D' M T d k l).comp (D.changeLF k l L D' M).toContinuousLinearMap =
      currentOnLF B D L T d k l := by
    apply (toBundleCurrent_bijective B D L d hp hq).1
    rw [toBundleCurrent_change,toBundleCurrent_right,toBundleCurrent_right]
  exact DFunLike.congr_fun e v

end

theorem theorem_2_132_manifold [SecondCountableTopology X]
    (P : Presentation A V r) (d : A.Pure n) (h : p ≤ n) (t : q ≤ n) :
    letI := d.charted
    letI := ChartedSpace.locallyCompactSpace (H n) X
    letI := borel X
    letI : BorelSpace X := ⟨rfl⟩
    SerreDuality (Partners.evaluation P) (baseMetric d)
      (FormTopology.canonical P) (FormTopology.canonical (Dual.bundle P).data)
      (baseExhaustion d) p q (n-p) (n-q) := by
  let := d.charted
  let := ChartedSpace.locallyCompactSpace (H n) X
  exact theorem_2_132_bundle P d h t

end ANNS.ChapterIII.SupportDuality

