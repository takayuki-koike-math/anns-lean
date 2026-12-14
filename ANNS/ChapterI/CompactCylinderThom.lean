module

public import ANNS.ChapterI.CompactCylinderIntegral
public import ANNS.ChapterI.CylinderLiftDifferential

/-! # The explicit compactly supported Thom form on a cylinder

For a smooth compactly supported scalar theta, this constructs theta dt wedge
eta in the actual test-form space. Its support, exterior derivative, and the
fiber-integral identity are proved for the concrete operators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p : ℕ}

def interval : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩

def thomFunction (θ : ℝ → ℝ) (η : E → E [⋀^Fin p]→L[ℝ] F)
    (z : ℝ × E) : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F := timeWedge (θ z.1 • η z.2)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem thom_support (θ : ℝ → ℝ) (η : E → E [⋀^Fin p]→L[ℝ] F) :
    tsupport (thomFunction θ η) ⊆ tsupport θ ×ˢ tsupport η := by
  apply closure_minimal _ ((isClosed_tsupport θ).prod (isClosed_tsupport η))
  intro z hz
  constructor
  · by_contra hn
    apply hz
    simp [thomFunction,image_eq_zero_of_notMem_tsupport hn]
  · by_contra hn
    apply hz
    simp [thomFunction,image_eq_zero_of_notMem_tsupport hn]

def thom (U : Opens E) (θ : TestFunction interval ℝ ⊤) (η : Tests E F p U) :
    Tests (ℝ × E) F (p+1) (cylinder U) :=
  ⟨thomFunction θ η,
   (timeWedge (E := E) (F := F) (p := p)).contDiff.comp
     ((θ.contDiff.comp contDiff_fst).smul (η.contDiff.comp contDiff_snd)),
   (θ.hasCompactSupport.prod η.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _)
     (thom_support θ η),
   (thom_support θ η).trans (prod_mono θ.tsupport_subset η.tsupport_subset)⟩

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem thom_apply (U : Opens E) (θ : TestFunction interval ℝ ⊤) (η : Tests E F p U) (z : ℝ × E) :
    thom U θ η z=timeWedge (θ z.1 • η z.2) := rfl

theorem d_thom (U : Opens E) (θ : TestFunction interval ℝ ⊤) (η : Tests E F p U) :
    testD (ℝ × E) F (p+1) (cylinder U) (thom U θ η)= -thom U θ (testD E F p U η) := by
  apply TestFunction.ext
  intro z
  obtain ⟨t,x⟩ := z
  rw [testD_apply]
  change extDeriv (fun z ↦ timeWedge (θ z.1 • η z.2)) (t,x)=
    -timeWedge (θ t • testD E F p U η x)
  have hβ : DifferentiableAt ℝ (fun z : ℝ × E ↦ θ z.1 • η z.2) (t,x) :=
    ((θ.contDiff.comp contDiff_fst).smul (η.contDiff.comp contDiff_snd)).differentiable (by simp) (t,x)
  rw [d_timeWedge hβ]
  change -timeWedge (extDeriv (θ t • (η : E → _)) x)= -timeWedge (θ t • testD E F p U η x)
  rw [extDeriv_smul,testD_apply]

variable [CompleteSpace F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem integrate_thom (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ t in (0 : ℝ)..1,θ t)=1) (η : Tests E F p U) :
    integrate U (thom U θ η)=η := by
  apply TestFunction.ext
  intro x
  rw [integrate_apply]
  simp only [thom_apply,timeContraction_timeWedge]
  rw [intervalIntegral.integral_smul_const,hθ,one_smul]

end ANNS.CompactCylinder
