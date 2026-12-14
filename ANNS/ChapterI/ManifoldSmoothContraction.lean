module

public import ANNS.ChapterI.ManifoldCohomologyHomotopy
public import ANNS.ChapterI.ManifoldZeroCohomology

/-! # I.8.43: actual primitives from a smooth contraction of a manifold

The contraction is defined on an open neighborhood of the time cylinder.
The previously constructed integral operator supplies the primitive of every
closed positive-degree form. Zeroth cohomology is computed by evaluation,
without adding connectedness as an extra hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ))) {p : ℕ}

theorem smoothPullback_const_positive (a : M) (f : SmoothForms (m := p+1) A) :
    smoothPullback A D (fun _ ↦ a) contMDiff_const f=0 := by
  apply scalar_ext D
  intro x v
  rw [scalarEvaluation_smoothPullback,map_zero,scalarEvaluation_apply]
  simp only [mfderiv_const,zero_apply]
  exact ContinuousAlternatingMap.map_zero _

theorem smoothPullback_const_zero (a : M) (f : SmoothForms (m := 0) A) :
    smoothPullback A D (fun _ ↦ a) contMDiff_const f=
      ManifoldZeroCohomology.constantForm D (ManifoldZeroCohomology.value A f a) := by
  apply scalar_ext D
  intro x v
  rw [scalarEvaluation_smoothPullback,scalarEvaluation_apply,scalarEvaluation_apply,
    ManifoldZeroCohomology.constantForm_scalar]
  change scalarForm A f a _=scalarForm A f a (fun i : Fin 0 ↦ i.elim0)
  congr 1
  exact Subsingleton.elim _ _

end ANNS.ManifoldFormMaps

namespace ANNS.ManifoldHomotopy
open ManifoldSimplexCurrents ManifoldExteriorDerivative ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := E) (N := M)) (a : M)
    (h0 : (fun x ↦ H.map (0,x))=fun _ ↦ a) (h1 : (fun x ↦ H.map (1,x))=id) {p : ℕ}

include h1 in
theorem atTime_identity (f : SmoothForms (m := p) A) : atTime A A H 1 right_mem_uIcc f=f := by
  change smoothPullback A A (fun x ↦ H.map (1,x)) (H.sliceSmooth 1 right_mem_uIcc) f=f
  rw [smoothPullback_congr A A _ (H.sliceSmooth 1 right_mem_uIcc) id contMDiff_id h1,smoothPullback_id]

include h0 in
theorem atTime_constant_positive (f : SmoothForms (m := p+1) A) : atTime A A H 0 left_mem_uIcc f=0 := by
  change smoothPullback A A (fun x ↦ H.map (0,x)) (H.sliceSmooth 0 left_mem_uIcc) f=0
  rw [smoothPullback_congr A A _ (H.sliceSmooth 0 left_mem_uIcc) (fun _ ↦ a) contMDiff_const h0,
    smoothPullback_const_positive]

include h0 h1 in
theorem contraction_primitive (f : SmoothForms (m := p+1) A) (hf : smoothD A f=0) :
    smoothD A (operator A A H f)=f := by
  rw [closed_primitive A A H f hf,atTime_identity A H h1,
    atTime_constant_positive A H a h0,sub_zero]

include h0 h1 in
theorem contraction_positive_subsingleton : Subsingleton (ManifoldDeRham.Cohomology A (p+1)) := by
  have hr : ManifoldDeRham.boundaries A (p+1)=⊤ := by
    apply top_unique
    intro f _
    refine ⟨operator A A H f.val,?_⟩
    apply Subtype.ext
    exact contraction_primitive A H a h0 h1 f.val f.property
  unfold ManifoldDeRham.Cohomology
  rw [hr]
  infer_instance

include h0 h1 in
theorem contraction_closed_zero (f : SmoothForms (m := 0) A) (hf : smoothD A f=0) :
    f=ManifoldZeroCohomology.constantForm A (ManifoldZeroCohomology.value A f a) := by
  have he := closed_zero_endpoints A A H f hf
  rw [atTime_identity A H h1] at he
  change f=smoothPullback A A (fun x ↦ H.map (0,x)) (H.sliceSmooth 0 left_mem_uIcc) f at he
  rwa [smoothPullback_congr A A _ (H.sliceSmooth 0 left_mem_uIcc) (fun _ ↦ a) contMDiff_const h0,
    smoothPullback_const_zero] at he

def contraction_zero_cyclesEquiv : ManifoldDeRham.cycles A 0 ≃ₗ[ℂ] ℂ where
  toFun f := ManifoldZeroCohomology.value A f.val a
  invFun := ManifoldZeroCohomology.constantCycle A
  left_inv f := Subtype.ext (contraction_closed_zero A H a h0 h1 f.val f.property).symm
  right_inv z := ManifoldZeroCohomology.value_constantForm A z a
  map_add' f g := (scalarEvaluation A a (fun i : Fin 0 ↦ i.elim0)).map_add f.val g.val
  map_smul' z f := (scalarEvaluation A a (fun i : Fin 0 ↦ i.elim0)).map_smul z f.val

def contraction_zero_equiv : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] ℂ :=
  (ManifoldDeRham.zeroEquiv A).trans (contraction_zero_cyclesEquiv A H a h0 h1)

end ANNS.ManifoldHomotopy
