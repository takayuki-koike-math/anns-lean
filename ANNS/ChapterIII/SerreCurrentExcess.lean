module

public import ANNS.ChapterIII.SerreGlobalCurrentEquiv
public import ANNS.ChapterIII.SerreTransposeBoundaries
public import ANNS.ChapterIII.ExcessDolbeault

/-! # ANNS III.2.132. The actual cochain groups above top antiholomorphic degree -/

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
variable [SigmaCompactSpace X] (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

omit [T2Space X] [SigmaCompactSpace X] in
include d in
theorem current_excess (he : n < p ∨ n < q) (T : P.CurrentForm ⊤ p q) : T = 0 := by
  apply CurrentForm.ext
  intro c hc i
  by_cases h : (c.base : Set X).Nonempty
  · have dim := current_dim c d h
    refine (formula_93 (T.degree c hc i)).symm.trans ?_
    apply Finset.sum_eq_zero
    intro J _
    apply Finset.sum_eq_zero
    intro K _
    have hj := Fintype.card_le_of_injective J J.injective
    have hk := Fintype.card_le_of_injective K K.injective
    simp only [Fintype.card_fin] at hj hk
    omega
  exact current_empty c h _ _

omit [T2Space X] [SigmaCompactSpace X] in
include d in
theorem above_current (p : ℕ) : Subsingleton (P.CurrentForm ⊤ p (n+1)) :=
  ⟨fun x y => (current_excess d (Or.inr (Nat.lt_succ_self n)) x).trans
    (current_excess d (Or.inr (Nat.lt_succ_self n)) y).symm⟩

theorem above_compact_current (p : ℕ) : Subsingleton (compactK P d p (n+1)) := by
  have := above_current (P := P) d p
  exact Subtype.val_injective.subsingleton

omit [T2Space X] [SigmaCompactSpace X] in
include d in
theorem above_global (k : ℕ) : Subsingleton (D.Global k (n+1)) := by
  have he (u : D.Global k (n+1)) : D.readForm k (n+1) u = 0 :=
    Hodge.form_excess d (Or.inr (Nat.lt_succ_self n)) _
  exact ⟨fun x y => (D.readForm k (n+1)).injective ((he x).trans (he y).symm)⟩

omit [SigmaCompactSpace X] in
include d in
theorem above_lf (k : ℕ) : Subsingleton (D.LF k (n+1) L) := by
  have := above_global D d k
  exact (show Injective (D.into k (n+1) L) from Subtype.val_injective).subsingleton

end ANNS.ChapterIII.SupportDuality
