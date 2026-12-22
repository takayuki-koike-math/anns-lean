module

public import ANNS.ChapterIII.SerreChartCarrier

/-! # ANNS III.2.132. Recovering test components inside a display -/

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

variable (v : carried C L p q a.val.base)

theorem component_exists (i : Fin r) : ∃ η : Tests a.val.domain,
    includeForm a.val.domain η = (readLF C L p q v.val).val a i := by
  obtain ⟨K,hK,e⟩ := v.property
  choose f hf _ using coefficient_test C L a K hK (v := v.val) e i
  refine ⟨∑ J, ∑ H', f J H' ⊗ₜ[ℂ] monomial J H',?_⟩
  simp only [map_sum,includeForm_pure,hf]
  exact formula_93 ((readLF C L p q v.val).degree a.val a.property i)

def component (p q : ℕ) (i : Fin r) :
    carried C L p q a.val.base →ₗ[ℂ] Tests a.val.domain where
  toFun w := (component_exists C L a w i).choose
  map_add' u w := by
    apply includeForm_injective a.val.domain
    rw [map_add,(component_exists C L a _ i).choose_spec,(component_exists C L a u i).choose_spec,
      (component_exists C L a w i).choose_spec]
    change (readLF C L p q (u.val + w.val)).val a i = _
    rw [map_add]
    rfl
  map_smul' z u := by
    apply includeForm_injective a.val.domain
    rw [RingHom.id_apply,map_smul,(component_exists C L a _ i).choose_spec,
      (component_exists C L a u i).choose_spec]
    change (readLF C L p q (z • u.val)).val a i = _
    rw [map_smul]
    rfl

theorem component_column (i : Fin r) :
    includeForm a.val.domain (component C L a p q i v) = (readLF C L p q v.val).val a i :=
  (component_exists C L a v i).choose_spec

theorem component_type (i : Fin r) :
    component C L a p q i v ∈ forms (Test a.val.domain) a.val.dim p q := by
  rw [← includeForm_type,component_column]
  exact (readLF C L p q v.val).degree a.val a.property i

theorem component_at (i : Fin r) {x : X} (hx : x ∈ a.val.base) :
    ev (a.val.e x) (component C L a p q i v) = atLF C L p q a.val x i v.val := by
  rw [← include_ev,component_column,atLF_formula C L a _ hx]

theorem component_insert (i : Fin r) {η : Tests a.val.domain}
    (t : η ∈ forms (Test a.val.domain) a.val.dim p q) (j : Fin r) :
    component C L a p q j ⟨testInsert C L a p q i η,insertion_mem_carried C L a p q i η⟩ =
      if j = i then η else 0 := by
  apply includeForm_injective a.val.domain
  rw [component_column,testInsert_column C L a i t]
  split <;> simp

theorem component_sum :
    ∑ i, testInsert C L a p q i (component C L a p q i v) = v.val := by
  apply atLF_ext_inside C L a
  · intro x hx j
    rw [map_sum]
    simp only [testInsert_here C L a _ (component_type C L a v _) hx,include_ev,
      component_at C L a v _ hx,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  intro c x hx hn j
  rw [carried_outside C L v.property c hx hn,map_sum]
  exact Finset.sum_eq_zero fun _ _ => testInsert_outside C L a _ _ p q c hx hn j

end ANNS.ChapterIII.SupportDuality
