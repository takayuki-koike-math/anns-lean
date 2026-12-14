module

public import ANNS.ChapterI.GreeneWeakRegularity
public import ANNS.ChapterI.GreeneMetricContinuation
public import ANNS.ChapterI.ContinuousDual

/-! # Separating continuous restrictions to a compact subset
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

theorem separates_closure {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ Y) {y : Y} (hy : y ∉ S.topologicalClosure) :
    ∃ φ : Y →L[ℝ] ℝ,(∀ x ∈ S,φ x = 0) ∧ φ y ≠ 0 := by
  let N := S.topologicalClosure
  let : IsClosed (N : Set Y) := S.isClosed_topologicalClosure
  have hz : N.mkQ y ≠ 0 := fun h ↦ hy ((Submodule.Quotient.mk_eq_zero N).mp h)
  obtain ⟨f,hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hz
  refine ⟨f.comp N.mkQL,fun x hx ↦ ?_,hf⟩
  change f (N.mkQ x) = 0
  rw [show N.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero N).mpr (S.le_topologicalClosure hx),map_zero]

variable {X : Type*} [TopologicalSpace X] (D : Set X)

theorem restriction_extension :
    ∃ J : (X → ℝ) →ₗ[ℝ] C(D,ℝ),∀ f : X → ℝ,Continuous f → ∀ x : D,J f x = f x := by
  let S : Submodule ℝ (X → ℝ) :=
    { carrier := {f | Continuous f}
      add_mem' := fun {_ _} hf hg ↦ Continuous.add hf hg
      zero_mem' := continuous_const
      smul_mem' := fun r _ h ↦ Continuous.const_smul h r }
  let J : S →ₗ[ℝ] C(D,ℝ) :=
    { toFun f := ⟨fun x ↦ f.val x,Continuous.comp f.property continuous_subtypeVal⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨L,h⟩ := J.exists_extend
  exact ⟨L,fun f hf x ↦ DFunLike.congr_fun (LinearMap.congr_fun h ⟨f,hf⟩) x⟩

/-- An arbitrary linear extension is only evaluated on continuous functions. -/
def traceOn := (restriction_extension D).choose

theorem traceOn_apply {f : X → ℝ} (hf : Continuous f) (x : D) : traceOn D f x = f x :=
  (restriction_extension D).choose_spec _ hf x

theorem traceOn_norm [CompactSpace D] {f : X → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ p,|f p| ≤ r) : ‖traceOn D f‖ ≤ r := by
  apply (ContinuousMap.norm_le _ hr).mpr
  intro x
  rw [traceOn_apply D hf,Real.norm_eq_abs]
  exact hb _

end ANNS.GreeneWu
