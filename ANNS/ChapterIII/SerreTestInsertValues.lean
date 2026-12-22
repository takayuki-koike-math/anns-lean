module

public import ANNS.ChapterIII.SerreTestInsert

/-! # ANNS III.2.132. Values and support of a test insertion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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
    (a : P.Inside ⊤) (s : Slot a.val.dim r p q)

variable (i : Fin r) {η : Tests a.val.domain}

theorem testInsert_here (hη : η ∈ forms (Test a.val.domain) a.val.dim p q)
    {x : X} (hx : x ∈ a.val.base) (j : Fin r) :
    atLF C L p q a.val x j (testInsert C L a p q i η) =
      if j = i then evaluate a.val.domain (a.val.e x) (includeForm a.val.domain η) else 0 := by
  refine form_induction (fun w => atLF C L p q a.val x j (testInsert C L a p q i w) =
    if j = i then evaluate a.val.domain (a.val.e x) (includeForm a.val.domain w) else 0)
    ?_ ?_ ?_ ?_ hη
  · intro φ J K
    rw [testInsert_basic,atLF_probe_here C L a _ _ hx,includeForm_pure,evaluate_basic]
    by_cases e : j = i
    · subst j
      simp only [DisplayProbe.unit,Pi.single_eq_same,ite_true]
      rfl
    simp [e,DisplayProbe.unit,Pi.single_eq_of_ne]
  · simp
  · intro u v a b
    rw [map_add,map_add,a,b,map_add,map_add]
    split <;> simp
  · intro c v a
    rw [map_smul,map_smul,a,map_smul,map_smul]
    split <;> simp

theorem testInsert_outside (η : Tests a.val.domain) (p q : ℕ)
    (c : P.Display) {x : X} (hx : x ∈ c.base) (hy : x ∉ a.val.base) (j : Fin r) :
    atLF C L p q c x j (testInsert C L a p q i η) = 0 := by
  simp only [testInsert,LinearMap.sum_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    map_sum,atLF_probe C L a _ _ c hx,frameValue,ite_eq_right hy,smul_zero,Finset.sum_const_zero]

end ANNS.ChapterIII.SupportDuality
