module

public import ANNS.ChapterIII.SerreInsertCarrier

/-! # ANNS III.2.132. Commutation of extension by zero with Dolbeault differentiation. -/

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
variable {P : Presentation A V r} (C : FormTopology.Cover P)
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
variable [T2Space X] (L : CompactExhaustion X) {p q : ℕ}
    (a : P.Inside ⊤)
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame

variable {η : Tests a.val.domain} (i : Fin r)

theorem testInsert_column (t : η ∈ forms (Test a.val.domain) a.val.dim p q) (j : Fin r) :
    (readLF C L p q (testInsert C L a p q i η)).val a j =
      if j = i then includeForm a.val.domain η else 0 := by
  apply evaluate_ext
  intro z hz
  have h := testInsert_here C L a i t (a.val.from_domain hz) j
  rw [atLF_formula C L a _ (a.val.from_domain hz),a.val.e.right_inv hz.1] at h
  rw [h]
  split <;> simp

theorem dCompact_column (v : C.LF p q L) (j : Fin r) :
    (readLF C L p (q+1) (C.dCompact p L q v)).val a j =
      onForms a.val.domain .anti ((readLF C L p q v).val a j) := rfl

theorem testInsert_dbar (t : η ∈ forms (Test a.val.domain) a.val.dim p q) :
    C.dCompact p L q (testInsert C L a p q i η) =
      testInsert C L a p (q+1) i (onTests a.val.domain .anti η) := by
  have h : onTests a.val.domain .anti η ∈ forms (Test a.val.domain) a.val.dim p (q+1) :=
    anti_shift _ t
  apply atLF_ext_inside C L a
  · intro x hx j
    rw [atLF_formula C L a _ hx,dCompact_column,testInsert_column C L a i t,
      testInsert_here C L a i h hx,includeForm_derivative]
    split <;> simp
  · intro c x hx hn j
    rw [testInsert_outside C L a i _ _ _ c hx hn]
    obtain ⟨K,hK,d⟩ := testInsert_carried C L a i η p q
    exact (C.fixed_iff p (q+1) K _).mp
      (dCompact_fixed C L K (u := testInsert C L a p q i η) d) c x hx
      (fun b => hn (hK b)) j

end ANNS.ChapterIII.SupportDuality
