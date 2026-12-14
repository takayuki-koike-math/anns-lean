module

public import ANNS.ChapterI.DifferentialOperatorContinuity
public import ANNS.ChapterI.SmoothPartialLocality

/-! # Differential operators preserve germs, supports and the actual test LF space

Locality is proved from the actual coordinate expression. Compact support
and continuity on the constructed test-section space are consequences.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B) {m : ℕ} (P : C.DifferentialOperator m)

theorem differentialOperator_local {U : Set M} (hU : IsOpen U) (f g : C.compatible)
    (he : ∀ x ∈ U,C.glue f x=C.glue g x) {x : M} (hx : x ∈ U) :
    C.glue (P.map f) x=C.glue (P.map g) x := by
  obtain ⟨j,hj⟩ := C.covers x
  let V := (C.chart j).target ∩ (C.chart j).symm ⁻¹' U
  have hV : IsOpen V := (C.chart j).symm.isOpen_inter_preimage hU
  have hy : C.chart j x ∈ V := ⟨(C.chart j).map_source hj,by
    change (C.chart j).symm (C.chart j x) ∈ U
    rwa [(C.chart j).left_inv hj]⟩
  have hcoords : EqOn (C.coordinateValue f j) (C.coordinateValue g j) V := by
    intro y hY
    rw [← C.coordinateEvaluation_apply f j hY.1,← C.coordinateEvaluation_apply g j hY.1]
    change (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) (C.glue f ((C.chart j).symm y))=
      (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) (C.glue g ((C.chart j).symm y))
    rw [he _ hY.2]
  rw [C.glue_eq _ j hj,C.glue_eq _ j hj]
  apply congrArg ((C.trivialization j).symmₗ ℂ x)
  change C.coordinateValue (P.map f) j (C.chart j x)=C.coordinateValue (P.map g) j (C.chart j x)
  rw [P.expression _ j _ hy.1,P.expression _ j _ hy.1]
  funext a
  unfold CoordinatePDE.applyOperator
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (_*·)
  exact SmoothPartials.partial_congr_on (Pi.basisFun ℝ (Fin n)) z.2 hV
    (fun y hY ↦ congrFun (hcoords hY) b) hy

theorem differentialOperator_supported {K : Set M} (hK : IsClosed K)
    (f : C.compatible) (hf : f ∈ C.supported K) : P.map f ∈ C.supported K := by
  intro x hx
  change C.glue (P.map f) x=0
  have H := C.differentialOperator_local P hK.isOpen_compl f 0
    (fun y hy ↦ by change C.globalEvaluation y f=C.globalEvaluation y 0; rw [hf y hy,map_zero]) hx
  rw [map_zero] at H
  change C.glue (P.map f) x=C.globalEvaluation x 0 at H
  simpa only [map_zero] using H

theorem differentialOperator_closedSupport (f : C.compatible) :
    C.closedSupport (P.map f) ⊆ C.closedSupport f :=
  (C.mem_supported_iff isClosed_closure _).mp
    (C.differentialOperator_supported P isClosed_closure f
      ((C.mem_supported_iff isClosed_closure f).mpr Subset.rfl))

def supportedDifferentialOperator {K : Set M} (hK : IsClosed K) :
    C.supported K →L[ℂ] C.supported K :=
  ((C.differentialOperatorCLM P).comp (C.supported K).subtypeL).codRestrict (C.supported K)
    (fun f ↦ C.differentialOperator_supported P hK f.val f.property)

variable [T2Space M]

def compactDifferentialOperator : C.compactSections →ₗ[ℂ] C.compactSections where
  toFun f := ⟨P.map f.val,by
    obtain ⟨K,hK,hf⟩ := f.property
    exact ⟨K,hK,C.differentialOperator_supported P hK.isClosed f.val hf⟩⟩
  map_add' f g := Subtype.ext (P.map.map_add f.val g.val)
  map_smul' c f := Subtype.ext (P.map.map_smul c f.val)

def testDifferentialOperator (K : CompactExhaustion M) : C.TestSpace K →L[ℂ] C.TestSpace K where
  toLinearMap := C.compactDifferentialOperator P
  cont := by
    apply (C.testSpace_continuous_iff K (W := C.TestSpace K) (C.compactDifferentialOperator P)).mpr
    intro j
    exact (C.stageInclusion K j).continuous.comp
      (C.supportedDifferentialOperator P (K.isCompact j).isClosed).continuous

theorem testDifferentialOperator_forget (K : CompactExhaustion M) (f : C.TestSpace K) :
    C.forget K (C.testDifferentialOperator P K f)=C.differentialOperatorCLM P (C.forget K f) := rfl

end ANNS.SmoothBundle.CoordinateCover
