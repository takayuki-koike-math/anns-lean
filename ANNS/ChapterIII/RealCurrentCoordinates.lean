module

public import ANNS.ChapterIII.RealTestSubstitution

/-! # ANNS III.2.114. Real and imaginary directions on distributions -/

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

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open ComplexGeometry.Atlas.Paired
open scoped ComplexOrder
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

open ANNS.TestFunctions

abbrev J (n : ℕ) := ComplexGeometry.Atlas.Paired.join n

def realDomain (Ω : Opens (H n)) : Opens (Chart (n * 2)) :=
  ⟨J n ⁻¹' (Ω : Set (H n)),Ω.isOpen.preimage (J n).continuous⟩

theorem in_real (hx : x ∈ Ω) : (J n).symm x ∈ realDomain Ω := by
  change J n ((J n).symm x) ∈ Ω
  rwa [(J n).apply_symm_apply]

def inComplex (Ω : Opens (H n)) : Space (realDomain Ω) →L[ℂ] Test Ω :=
  realTest (J n).symm (fun _ h ↦ h)

def inReal (Ω : Opens (H n)) : Test Ω →L[ℂ] Space (realDomain Ω) :=
  realTest (J n) (fun _ h ↦ in_real h)

theorem inComplex_real (φ : Test Ω) : inComplex Ω (inReal Ω φ) = φ := by
  apply TestFunction.ext
  intro z
  change φ (J n ((J n).symm z)) = φ z
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem inComplex_dir (φ : Space (realDomain Ω)) (i : Fin (n*2)) :
    inComplex Ω (directionTest i φ) =
      testDirection Ω (J n (Pi.single i 1)) (inComplex Ω φ) := by
  apply TestFunction.ext
  intro z
  rw [testDirection_eq]
  change directionTest i φ ((J n).symm z) =
    fderiv ℝ (φ ∘ (J n).symm) z (J n (Pi.single i 1))
  rw [directionTest_apply,Pi.basisFun_apply,
    fderiv_comp z (φ.contDiff.differentiable (by simp) _) ((J n).symm.differentiable _),
    ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply]
  simp

def asReal (T : Current Ω) : LocalDistribution (realDomain Ω) := T.comp (inComplex Ω)

theorem real_apply (T : Current Ω) (φ : Space (realDomain Ω)) :
    asReal T φ = T (inComplex Ω φ) := rfl

end ANNS.ChapterIII.LocalDolbeault
