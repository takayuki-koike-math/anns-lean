module

public import ANNS.ChapterI.NativeIdentityScalarForms
public import ANNS.ChapterI.FlatPrimalDeRham
public import ANNS.ChapterI.ManifoldDeRhamComplex
public import ANNS.ChapterI.NonnegativeCohomologyEquiv

/-! # The general scalar identification preserves the actual differential

Both the native flat connection and the original scalar exterior derivative
have their proved coordinate formula. This identifies their actual complexes
and kernel/image cohomology, including degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeIdentityFlat
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance scalarDifferentialPrimalGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance scalarDifferentialPrimalModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance
local instance scalarDifferentialModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarDifferentialModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarDifferentialModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance scalarDifferentialFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance scalarDifferentialSmoothGroup : ∀ p,AddCommGroup (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance scalarDifferentialSmoothModule : ∀ p,Module ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance scalarDifferentialTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance scalarDifferentialTangentSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

include ht in
theorem toScalar_d_coordinate (p : ℕ) (η : Primal.Forms A p) (j : A.Index) {y : E}
    (hy : y ∈ (A.chart j).target) :
    ManifoldExteriorDerivative.coordinate (A.chart j)
      (toScalarSection c hc (FlatPrimalDeRham.d c hc A p η).val) y=
        extDeriv (ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val)) y := by
  rw [scalar_coordinate c hc A ht _ j hy]
  change ScalarPrimalForms.formEquiv E (Fin (p+1))
    (Primal.coordinate A (Primal.smoothD A (c.nativePrimalConnection hc A) η).val j y)=_
  rw [Primal.smoothD_coordinate A (c.nativePrimalConnection hc A) η j hy,c.nativePrimal_localD]
  have he : ManifoldExteriorDerivative.coordinate (A.chart j) (toScalarSection c hc η.val) =ᶠ[𝓝 y]
      (fun z ↦ ScalarPrimalForms.formEquiv E (Fin p) (Primal.coordinate A η.val j z)) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
    exact scalar_coordinate c hc A ht η.val j hz
  rw [he.extDeriv_eq,ScalarPrimalForms.extDeriv_formEquiv _
    (((η.property j).contDiffAt ((A.chart j).open_target.mem_nhds hy)).differentiableAt (by simp))]

theorem scalarFormsEquiv_d (p : ℕ) (η : Primal.Forms A p) :
    scalarFormsEquiv c hc A ht D (p+1) (FlatPrimalDeRham.d c hc A p η)=
      ManifoldDeRham.d D p (scalarFormsEquiv c hc A ht D p η) := by
  change toScalarForm c hc A ht D (FlatPrimalDeRham.d c hc A p η)=
    ManifoldExteriorDerivative.smoothD D (toScalarForm c hc A ht D η)
  apply ManifoldExteriorDerivative.scalarForm_injective D
  rw [scalarForm_toScalarForm,ManifoldExteriorDerivative.smoothD_scalarForm,scalarForm_toScalarForm]
  funext x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hlocal : toScalarSection c hc (FlatPrimalDeRham.d c hc A p η).val x=
      ManifoldExteriorDerivative.inChart (A.chart j) (toScalarSection c hc η.val) x := by
    rw [← ChartScalarReconstruction.section_coordinate (A.chart j) (A.modelCover.chart_smooth j)
      (toScalarSection c hc (FlatPrimalDeRham.d c hc A p η).val) hj]
    change (ManifoldExteriorDerivative.coordinate (A.chart j)
      (toScalarSection c hc (FlatPrimalDeRham.d c hc A p η).val) (A.chart j x)).compContinuousLinearMap _=_
    rw [toScalar_d_coordinate c hc A ht p η j ((A.chart j).map_source hj)]
    rfl
  refine hlocal.trans ?_
  let k := (D.modelCover.covers x).choose
  have hk : x ∈ (D.chart k).source := (D.modelCover.covers x).choose_spec
  have hsm := ManifoldExteriorDerivative.coordinate_smooth D (toScalarForm c hc A ht D η) k
  rw [scalarForm_toScalarForm] at hsm
  exact ManifoldExteriorDerivative.inChart_eq (A.chart j) (D.chart k)
    (A.modelCover.chart_smooth j) (D.modelCover.chart_smooth k) _ hj hk
    ((hsm.contDiffAt ((D.chart k).open_target.mem_nhds ((D.chart k).map_source hk))).differentiableAt (by simp))

def scalarCohomologyEquiv (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] ManifoldDeRham.Cohomology D p :=
  NonnegativeCohomology.cohomologyEquiv (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (ManifoldDeRham.d D) (ManifoldDeRham.d_square D) (scalarFormsEquiv c hc A ht D)
    (scalarFormsEquiv_d c hc A ht D) p

theorem scalarCohomologyEquiv_classOf (p : ℕ) (η : FlatPrimalDeRham.cycles c hc A p) :
    scalarCohomologyEquiv c hc A ht D p (FlatPrimalDeRham.classOf c hc A p η)=
      ManifoldDeRham.classOf D p ⟨scalarFormsEquiv c hc A ht D p η.val,by
        change ManifoldDeRham.d D p (scalarFormsEquiv c hc A ht D p η.val)=0
        rw [← scalarFormsEquiv_d,η.property,map_zero]⟩ := rfl

end ANNS.NativeIdentityFlat
