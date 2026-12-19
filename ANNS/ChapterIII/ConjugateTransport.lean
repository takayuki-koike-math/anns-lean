module

public import ANNS.ChapterIII.CurrentOverlap
public import ANNS.ChapterIII.CurrentReality
public import ANNS.ChapterIII.Formula93

/-! # ANNS III.2.118. Complex conjugation of distribution coefficients and coordinate changes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent

theorem bar_degree {M : Type} [AddCommGroup M] [Module ℂ M] (C : M →ₗ⋆[ℂ] M)
    {S : Field M n} (h : S ∈ forms M n p q) : barField C S ∈ forms M n q p := by
  induction h using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨a,j,k,rfl⟩ := hv
    rw [barField_basic,map_mul,bar_hol,bar_anti,word_comm .anti .hol,TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ _ (pure_mem _ _ _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

theorem current_twice (S : Field (Current U) n) :
    barField (barCurrent U) (barField (barCurrent U) S) = S := by
  induction S using TensorProduct.inductionOn with
  | tmul T v =>
    rw [barField_basic,barField_basic,barAlg_twice]
    suffices barCurrent U (barCurrent U T) = T by rw [this]
    apply ContinuousLinearMap.ext
    intro φ
    change conj (conj (T (barTest (barTest φ)))) = _
    rw [barTest_barTest,starRingEnd_self_apply]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

theorem restrict_bar (i : U ≤ V) (S : Field (Current V) n) :
    restrict i (barField (barCurrent V) S) = barField (barCurrent U) (restrict i S) := by
  induction S using TensorProduct.inductionOn with
  | tmul T v =>
    rw [barField_basic,Plurisubharmonic.PotentialCurrent.restrict,TensorProduct.map_tmul,TensorProduct.map_tmul,barField_basic]
    suffices restrictScalar i (barCurrent V T) = barCurrent U (restrictScalar i T) by rw [this]; rfl
    apply ContinuousLinearMap.ext
    intro φ
    change conj (T (barTest (TestFunction.monoCLM ℂ φ))) =
      conj (T (TestFunction.monoCLM ℂ (barTest φ)))
    apply congrArg (fun v ↦ conj (T v))
    apply TestFunction.ext
    intro z
    rw [barTest_apply,extend_eq i,extend_eq i,barTest_apply]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

variable {m : ℕ} {V' : Opens (H m)} {F : H n → H m} {G : H m → H n}

theorem transport_bar (h : Biholomorphic F G U V') (S : Field (Current V') m) :
    transport h (barField (barCurrent V') S) = barField (barCurrent U) (transport h S) := by
  apply action_ext
  intro φ v
  by_cases he : (U : Set (H n)).Nonempty
  · obtain rfl := h.dimension he
    rw [transport_action,action_bar,action_bar,transport_action,pullTest_bar]
  have hz : φ = 0 := by
    apply TestFunction.ext
    exact fun x ↦ φ.zero_on_compl (fun hx ↦ he ⟨x,hx⟩)
  simp only [hz,TensorProduct.zero_tmul,map_zero]

end ANNS.ChapterIII.LocalDolbeault
