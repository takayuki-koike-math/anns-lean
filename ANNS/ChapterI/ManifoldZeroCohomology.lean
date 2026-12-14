module

public import ANNS.ChapterI.ManifoldDeRhamComplex
public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.ZeroFormConstancy
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Zeroth de Rham cohomology of a connected smooth manifold

A closed genuine zero-form is locally constant: the claim is proved on
small coordinate balls using the actual exterior derivative. Evaluation
at any point therefore identifies H^0 with C on a preconnected manifold.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle ContinuousAlternatingMap
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldZeroCohomology
open ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def value (f : SmoothForms (m := 0) A) (x : M) : ℂ :=
  scalarForm A f x (fun i : Fin 0 ↦ i.elim0)

theorem coordinate_value (f : SmoothForms (m := 0) A) (j : A.Index) {x : M}
    (hx : x ∈ (A.chart j).source) :
    coordinate (A.chart j) (scalarForm A f) (A.chart j x) (fun i : Fin 0 ↦ i.elim0)=value A f x := by
  unfold coordinate value
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,(A.chart j).left_inv hx]
  congr 1
  exact Subsingleton.elim _ _

theorem closed_coordinate (f : SmoothForms (m := 0) A) (hf : smoothD A f=0) (j : A.Index)
    {y : E} (hy : y ∈ (A.chart j).target) :
    extDeriv (coordinate (A.chart j) (scalarForm A f)) y=0 := by
  rw [← smoothD_coordinate A f j hy,← coordinateCLM_apply A j hy,hf,_root_.map_zero]

theorem closed_locallyConstant (f : SmoothForms (m := 0) A) (hf : smoothD A f=0) :
    IsLocallyConstant (value A f) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (A.chart j).open_target _ ((A.chart j).map_source hj)
  refine ⟨(A.chart j).source ∩ (A.chart j) ⁻¹' Metric.ball (A.chart j x) r,
    (A.chart j).isOpen_inter_preimage Metric.isOpen_ball,⟨hj,Metric.mem_ball_self hr⟩,?_⟩
  intro z hz
  have he := FormHomotopy.closed_zero_form_constant Metric.isOpen_ball
    (convex_ball (A.chart j x) r).isPreconnected ((coordinate_smooth A f j).mono hball)
    (fun y hy ↦ closed_coordinate A f hf j (hball hy)) hz.2 (Metric.mem_ball_self hr)
  have hv := congrArg (fun η : E [⋀^Fin 0]→L[ℝ] ℂ ↦ η (fun i : Fin 0 ↦ i.elim0)) he
  rwa [coordinate_value A f j hz.1,coordinate_value A f j hj] at hv

def constantSection (z : ℂ) : Section (E := E) (M := M) 0 :=
  fun _ ↦ constOfIsEmpty ℝ E (Fin 0) z

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem constantSection_coordinate (z : ℂ) (c : OpenPartialHomeomorph M E) :
    coordinate c (constantSection (E := E) (M := M) z)=fun _ ↦ constOfIsEmpty ℝ E (Fin 0) z := by
  funext y
  ext v
  rfl

def constantForm (z : ℂ) : SmoothForms (m := 0) A :=
  ofScalarSection A (constantSection z) (fun j ↦ by
    rw [constantSection_coordinate]
    exact contDiffOn_const)

theorem constantForm_scalar (z : ℂ) : scalarForm A (constantForm A z)=constantSection z :=
  scalarForm_ofScalarSection A _ _

theorem value_constantForm (z : ℂ) (x : M) : value A (constantForm A z) x=z := by
  unfold value
  rw [constantForm_scalar]
  rfl

theorem d_constantForm (z : ℂ) : smoothD A (constantForm A z)=0 := by
  apply forms_ext A
  intro j y hy
  rw [_root_.map_zero,coordinateCLM_apply A j hy,smoothD_coordinate A _ j hy,
    constantForm_scalar,constantSection_coordinate,extDeriv,fderiv_const_apply]
  exact (alternatizeUncurryFinCLM ℝ E ℂ).map_zero

def constantCycle (z : ℂ) : ManifoldDeRham.cycles A 0 := ⟨constantForm A z,d_constantForm A z⟩

variable [PreconnectedSpace M]

def cyclesEquiv (a : M) : ManifoldDeRham.cycles A 0 ≃ₗ[ℂ] ℂ where
  toFun f := value A f.val a
  invFun := constantCycle A
  left_inv f := by
    apply Subtype.ext
    apply scalar_ext A
    intro x v
    change scalarForm A (constantForm A (value A f.val a)) x v=scalarForm A f.val x v
    rw [constantForm_scalar]
    have hc := (closed_locallyConstant A f.val f.property).apply_eq_of_preconnectedSpace a x
    change value A f.val a=scalarForm A f.val x v
    rw [hc]
    unfold value
    congr 1
    exact Subsingleton.elim _ _
  right_inv z := value_constantForm A z a
  map_add' f g := (scalarEvaluation A a (fun i : Fin 0 ↦ i.elim0)).map_add f.val g.val
  map_smul' z f := (scalarEvaluation A a (fun i : Fin 0 ↦ i.elim0)).map_smul z f.val

def cohomologyEquiv (a : M) : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] ℂ :=
  (ManifoldDeRham.zeroEquiv A).trans (cyclesEquiv A a)

theorem cohomologyEquiv_classOf (a : M) (f : ManifoldDeRham.cycles A 0) :
    cohomologyEquiv A a (ManifoldDeRham.classOf A 0 f)=value A f.val a := rfl

end ANNS.ManifoldZeroCohomology
