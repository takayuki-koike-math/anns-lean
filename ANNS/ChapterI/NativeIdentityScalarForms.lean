module

public import ANNS.ChapterI.NativeIdentityScalarSections
public import ANNS.ChapterI.ManifoldFormOperators

/-! # General native rank-one flat forms and the original scalar smooth forms

The two adapted chart covers may differ. No full-chart assumption occurs.
Both inverse maps preserve the actual scalar tangent form pointwise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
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
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

local instance scalarFormsNativeTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance scalarFormsNativeTangentSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def toScalarForm (η : Primal.Forms A p) : ManifoldSimplexCurrents.SmoothForms (m := p) D :=
  ManifoldExteriorDerivative.ofScalarSection D (toScalarSection c hc η.val)
    (fun j ↦ ManifoldExteriorDerivative.coordinate_smooth_of_cover A.chart A.modelCover.chart_smooth
      A.modelCover.covers (toScalarSection c hc η.val) (scalar_coordinate_smooth c hc A ht η)
      (D.chart j) (D.modelCover.chart_smooth j))

theorem scalarForm_toScalarForm (η : Primal.Forms A p) :
    ManifoldSimplexCurrents.scalarForm D (toScalarForm c hc A ht D η)=toScalarSection c hc η.val :=
  ManifoldExteriorDerivative.scalarForm_ofScalarSection D _ _

def fromScalarForm (η : ManifoldSimplexCurrents.SmoothForms (m := p) D) : Primal.Forms A p :=
  ⟨fromScalarSection c hc (ManifoldSimplexCurrents.scalarForm D η),fun j ↦
    (((ScalarPrimalForms.formEquiv E (Fin p)).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (ChartScalarReconstruction.coordinate_smooth (A.chart j) (A.modelCover.chart_smooth j) D η)).congr
        (fun _ hy ↦ native_coordinate_fromScalar c hc A ht _ j hy)⟩

theorem fromScalarForm_toScalarForm (η : Primal.Forms A p) :
    fromScalarForm c hc A ht D (toScalarForm c hc A ht D η)=η := by
  apply Subtype.ext
  change fromScalarSection c hc (ManifoldSimplexCurrents.scalarForm D (toScalarForm c hc A ht D η))=η.val
  rw [scalarForm_toScalarForm,fromScalar_toScalar]

theorem toScalarForm_fromScalarForm (η : ManifoldSimplexCurrents.SmoothForms (m := p) D) :
    toScalarForm c hc A ht D (fromScalarForm c hc A ht D η)=η := by
  apply ManifoldExteriorDerivative.scalarForm_injective D
  rw [scalarForm_toScalarForm]
  exact toScalar_fromScalar c hc _

def scalarFormsEquiv (p : ℕ) : Primal.Forms A p ≃ₗ[ℂ] ManifoldSimplexCurrents.SmoothForms (m := p) D where
  toFun := toScalarForm c hc A ht D
  invFun := fromScalarForm c hc A ht D
  left_inv := fromScalarForm_toScalarForm c hc A ht D
  right_inv := toScalarForm_fromScalarForm c hc A ht D
  map_add' η θ := by
    apply ManifoldExteriorDerivative.scalarForm_injective D
    rw [scalarForm_toScalarForm]
    funext x
    change ScalarPrimalForms.formEquiv _ _ (η.val x+θ.val x)=
      ManifoldFormMaps.scalarValueCLM D x (toScalarForm c hc A ht D η+toScalarForm c hc A ht D θ)
    rw [map_add,map_add]
    exact congrArg₂ (fun a b ↦ a+b)
      (congrFun (scalarForm_toScalarForm c hc A ht D η) x).symm
      (congrFun (scalarForm_toScalarForm c hc A ht D θ) x).symm
  map_smul' z η := by
    apply ManifoldExteriorDerivative.scalarForm_injective D
    rw [scalarForm_toScalarForm]
    funext x
    change ScalarPrimalForms.formEquiv _ _ (z • η.val x)=
      ManifoldFormMaps.scalarValueCLM D x (z • toScalarForm c hc A ht D η)
    rw [map_smul,map_smul]
    exact congrArg (fun a ↦ z • a) (congrFun (scalarForm_toScalarForm c hc A ht D η) x).symm

end ANNS.NativeIdentityFlat
