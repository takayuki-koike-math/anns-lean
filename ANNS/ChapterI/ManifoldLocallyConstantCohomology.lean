module

public import ANNS.ChapterI.ManifoldZeroCohomology
public import Mathlib.Topology.LocallyConstant.Algebra

/-! # Actual zeroth de Rham cohomology on a possibly disconnected manifold

Closed zero-forms are identified with locally constant functions. The
inverse is the genuine scalar zero-form, with smoothness and vanishing
exterior derivative proved in coordinates. Empty and disconnected
manifolds are included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle ContinuousAlternatingMap
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldZeroCohomology
open ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def locallyConstantSection (f : LocallyConstant M ℂ) : Section (E := E) (M := M) 0 :=
  fun x ↦ constOfIsEmpty ℝ E (Fin 0) (f x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem locallyConstantSection_coordinate (f : LocallyConstant M ℂ) (c : OpenPartialHomeomorph M E) :
    coordinate c (locallyConstantSection (E := E) f)=
      fun y ↦ constOfIsEmpty ℝ E (Fin 0) (f (c.symm y)) := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem locallyConstantSection_germ (f : LocallyConstant M ℂ) (c : OpenPartialHomeomorph M E)
    {y : E} (hy : y ∈ c.target) :
    coordinate c (locallyConstantSection (E := E) f) =ᶠ[𝓝 y]
      fun _ ↦ constOfIsEmpty ℝ E (Fin 0) (f (c.symm y)) := by
  rw [locallyConstantSection_coordinate]
  filter_upwards [(c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hy)).eventually
    (f.isLocallyConstant.eventually_eq (c.symm y))] with z hz
  exact congrArg (constOfIsEmpty ℝ E (Fin 0)) hz

def locallyConstantForm (f : LocallyConstant M ℂ) : SmoothForms (m := 0) A :=
  ofScalarSection A (locallyConstantSection f) (fun j _ hy ↦
    (contDiffAt_const.congr_of_eventuallyEq (locallyConstantSection_germ f (A.chart j) hy)).contDiffWithinAt)

theorem locallyConstantForm_scalar (f : LocallyConstant M ℂ) :
    scalarForm A (locallyConstantForm A f)=locallyConstantSection f :=
  scalarForm_ofScalarSection A _ _

theorem value_locallyConstantForm (f : LocallyConstant M ℂ) (x : M) :
    value A (locallyConstantForm A f) x=f x := by
  unfold value
  rw [locallyConstantForm_scalar]
  rfl

theorem d_locallyConstantForm (f : LocallyConstant M ℂ) : smoothD A (locallyConstantForm A f)=0 := by
  apply forms_ext A
  intro j y hy
  rw [_root_.map_zero,coordinateCLM_apply A j hy,smoothD_coordinate A _ j hy,locallyConstantForm_scalar,
    (locallyConstantSection_germ f (A.chart j) hy).extDeriv_eq]
  rw [extDeriv,fderiv_const_apply]
  exact (alternatizeUncurryFinCLM ℝ E ℂ).map_zero

def locallyConstantCycle (f : LocallyConstant M ℂ) : ManifoldDeRham.cycles A 0 :=
  ⟨locallyConstantForm A f,d_locallyConstantForm A f⟩

def locallyConstantCyclesEquiv : ManifoldDeRham.cycles A 0 ≃ₗ[ℂ] LocallyConstant M ℂ where
  toFun f := ⟨value A f.val,closed_locallyConstant A f.val f.property⟩
  invFun := locallyConstantCycle A
  left_inv f := by
    apply Subtype.ext
    apply scalar_ext A
    intro x v
    change scalarForm A (locallyConstantForm A ⟨value A f.val,closed_locallyConstant A f.val f.property⟩) x v=
      scalarForm A f.val x v
    rw [locallyConstantForm_scalar]
    change scalarForm A f.val x (fun i : Fin 0 ↦ i.elim0)=scalarForm A f.val x v
    congr 1
    exact Subsingleton.elim _ _
  right_inv f := by
    ext x
    exact value_locallyConstantForm A f x
  map_add' f g := by
    ext x
    exact (scalarEvaluation A x (fun i : Fin 0 ↦ i.elim0)).map_add f.val g.val
  map_smul' z f := by
    ext x
    exact (scalarEvaluation A x (fun i : Fin 0 ↦ i.elim0)).map_smul z f.val

def locallyConstantCohomologyEquiv : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] LocallyConstant M ℂ :=
  (ManifoldDeRham.zeroEquiv A).trans (locallyConstantCyclesEquiv A)

theorem locallyConstantCohomologyEquiv_classOf (f : ManifoldDeRham.cycles A 0) (x : M) :
    locallyConstantCohomologyEquiv A (ManifoldDeRham.classOf A 0 f) x=value A f.val x := rfl

end ANNS.ManifoldZeroCohomology
