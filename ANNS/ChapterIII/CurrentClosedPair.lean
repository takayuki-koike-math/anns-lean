module

public import ANNS.ChapterIII.CompactCurrentIntegral

/-! # ANNS III.2.146. Closed smooth forms annihilate exact compact currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

theorem pair_sub (T S : Forms P k) (ht : T ∈ Compact.dist P k)
    (hs : S ∈ Compact.dist P k) (α : P.BaseForm ⊤) :
    pair b (T-S) ((Compact.dist P k).sub_mem ht hs) α =
      pair b T ht α - pair b S hs α := by
  obtain ⟨K,hk,hT⟩ := (show ∃ K, IsCompact K ∧ Carries T K from ht)
  obtain ⟨J,hj,hS⟩ := (show ∃ J, IsCompact J ∧ Carries S J from hs)
  obtain ⟨w,hw,_⟩ := Weights.exists_inside P b (hk.union hj) isOpen_univ (subset_univ _)
  have hD : Carries (T-S) (K ∪ J) := by
    intro a ha
    change T.val a - S.val a = 0
    rw [hT a (ha.mono_right subset_union_left),hS a (ha.mono_right subset_union_right)]
    exact sub_self _
  rw [pair_eq b _ _ hD (hk.union hj) w hw,pair_eq b _ _ hT hk w (subset_union_left.trans hw),
    pair_eq b _ _ hS hj w (subset_union_right.trans hw),← mul_sub,
    Weights.applyTo,Weights.applyTo,Weights.applyTo,← Finset.sum_sub_distrib]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro i _
  simp only [localAction,LinearMap.comp_apply,Submodule.coe_sub,Pi.sub_apply,map_sub,
    LinearMap.sub_apply]

def ClosedTest (α : P.BaseForm ⊤) : Prop := ∀ a : P.Display,read a α.exterior = 0

omit [T2Space X] [SigmaCompactSpace X] in
theorem closed_real (v : P.ClosedReal ⊤ k) : ClosedTest (P.asBase v.val) := by
  intro a
  exact congrArg (fun t : P.RealForms ⊤ (k+1) => t.val ⟨a,le_top⟩) (LinearMap.mem_ker.mp v.property)

omit [T2Space X] [SigmaCompactSpace X] in
theorem weights_zero (T : Forms P k) (ha : ClosedTest α) (w : Weights P) :
    w.applyTo T α.exterior = 0 := by
  have h (w : Weights P) (i : w.I) : read (w.chart i) (w.piece α.exterior i) = 0 := by
    change _ * read (w.chart i) α.exterior = 0
    rw [ha,mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [h w i,map_zero]

theorem exact_zero (T : Forms P k) (ht : T ∈ Compact.dist P k) (ha : ClosedTest α) :
    pair b (differential P k T) (Compact.dist_d P ht) α = 0 := by
  rw [stokes b T ht α,pair,weights_zero T ha,mul_zero,mul_zero]

theorem pair_eq_of_eq {S T : Forms P k} {hs : S ∈ Compact.dist P k}
    {ht : T ∈ Compact.dist P k} (e : S = T) (α : P.BaseForm ⊤) :
    pair b S hs α = pair b T ht α := by subst S; rfl

theorem pair_congr (S T : Compact.distClosed P (k+1))
    (he : Compact.distClass P k S = Compact.distClass P k T) (ha : ClosedTest α) :
    pair b S.val.val S.property α = pair b T.val.val T.property α := by
  obtain ⟨u,hu⟩ := (Compact.d_equal P S T).mp he
  have h : differential P k u.val = S.val.val - T.val.val := congrArg Subtype.val hu
  rw [← sub_eq_zero,← pair_sub]
  exact (pair_eq_of_eq b (hs := (Compact.dist P (k+1)).sub_mem S.property T.property)
    (ht := Compact.dist_d P u.property) h.symm α).trans (exact_zero b u.val u.property ha)

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing