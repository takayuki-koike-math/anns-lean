module

public import ANNS.ChapterII.LocalDRScalarCurrentIso
public import ANNS.ChapterII.LocalDRTestInclusion

/-! # ANNS II.3.65, II.3.73. The canonical map on scalar current complexes and its formula on tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

namespace ScalarRestriction

open FunctionRegularity SheafModules Bundle
open scoped ContDiff Manifold
variable {E : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

local instance : ∀ p,AddCommGroup (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance

local instance : ∀ p, AddCommGroup (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, Module ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, TopologicalSpace (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, ContinuousSMul ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun p ↦ (D.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance : ∀ p, ContinuousConstSMul ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance



open ManifoldCurrents ManifoldExteriorDerivative ContinuousDualComplex

def testIncl (p : ℕ) : ManifoldCompactDeRham.Space D K p →L[ℂ] ManifoldDeRham.Space D p :=
  ((D.formCover (Fin p)).openTestForget ⊤).comp
    ((D.formCover (Fin p)).openTopEquiv K).symm.toContinuousLinearMap

theorem testIncl_d (p : ℕ) (f : ManifoldCompactDeRham.Space D K p) :
    smoothDCLM (p := p) D (testIncl D K p f) = testIncl D K (p+1) (testDifferential D K p f) :=
  rfl

def map (n : ℕ) : ManifoldCompactCurrent.integerComplex D n ⟶
    ManifoldCurrents.geometricComplex D K n :=
  integerMap (testDifferential D K) (fun p ↦ smoothDCLM (p := p) D)
    (testDifferential_square D K) (ManifoldDeRham.consecutive_d_zero D)
    (testIncl D K) (testIncl_d D K) n

theorem map_apply (n p : ℕ) (q : ℤ) (h : (n : ℤ)-p=q)
    (T : (ManifoldCompactCurrent.integerComplex D n).X q)
    (η : ManifoldCompactDeRham.Space D K p) :
    integerObjectEquivAt (testDifferential D K) (testDifferential_square D K) n p q h
        ((map D K n).f q T) η =
      integerObjectEquivAt (fun p ↦ smoothDCLM (p := p) D)
        (ManifoldDeRham.consecutive_d_zero D) n p q h T η.val :=
  congrArg (fun z ↦ z η) (integerMap_object (testDifferential D K)
    (fun p ↦ smoothDCLM (p := p) D) (testDifferential_square D K)
    (ManifoldDeRham.consecutive_d_zero D) (testIncl D K) (testIncl_d D K) n p q h T)

def forget (n : ℕ) (q : ℤ) : ManifoldCompactCurrent.IntegerCohomology D n q →ₗ[ℂ]
    ManifoldCurrents.GeometricCohomology D K n q :=
  (HomologicalComplex.homologyMap (map D K n) q).hom

end ScalarRestriction

end ANNS.ChapterII.LocalDeRham
