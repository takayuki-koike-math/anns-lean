module

public import ANNS.ChapterI.EllipticMeshSymbol
public import ANNS.ChapterI.EllipticFrozenEstimate

/-! # Smooth inverse of the frozen symbol away from the zero section

Use inversion on finite-dimensional real Banach spaces, retaining the actual complex coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

open scoped Matrix

abbrev Fiber (r : ℕ) := Fin r → ℂ

def packMatrix (r : ℕ) :
    (Fin r → Fin r → ℂ) →L[ℝ] (Fiber r →L[ℝ] Fiber r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap ((Matrix.of M).toLin'.restrictScalars ℝ)
      map_add' := by
        intro M N
        ext v i
        change ((Matrix.of (M+N)) *ᵥ v) i = ((Matrix.of M) *ᵥ v) i + ((Matrix.of N) *ᵥ v) i
        exact congrFun (Matrix.add_mulVec (Matrix.of M) (Matrix.of N) v) i
      map_smul' := by
        intro c M
        ext v i
        change (Matrix.of (c • M) *ᵥ v) i = (c • (Matrix.of M *ᵥ v)) i
        exact congrFun (Matrix.smul_mulVec c (Matrix.of M) v) i }

theorem packMatrix_apply (M : Fin r → Fin r → ℂ) (v : Fiber r) (i : Fin r) :
    packMatrix r M v i = ∑ j,M i j * v j := rfl

theorem invertible_of_injective {L : Fiber r →L[ℝ] Fiber r} (h : Injective L) :
    L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨h,LinearMap.surjective_of_injective (f := L.toLinearMap) h⟩).toContinuousLinearEquiv,rfl⟩

def frozenSymbol (A : Coefficients n r m) (x : Chart n) (y : Euclidean n) :
    Fiber r →L[ℝ] Fiber r :=
  packMatrix r (symbolMatrix A x (realCovector (flatten n y)))

theorem frozenSymbol_apply (A : Coefficients n r m) (x : Chart n) (y : Euclidean n)
    (v : Fiber r) : frozenSymbol A x y v = symbol A x (realCovector (flatten n y)) v := rfl

theorem frozenSymbol_smooth (A : Coefficients n r m) (x : Chart n) :
    ContDiff ℝ ∞ (frozenSymbol A x) := by
  unfold frozenSymbol
  apply (packMatrix r).contDiff.comp
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [symbolMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,monomial,realCovector]
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ (y:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem frozenSymbol_invertible (h : EllipticAt A x) {y : Euclidean n} (hy : y ≠ 0) :
    (frozenSymbol A x y).IsInvertible :=
  invertible_of_injective (h _ ((map_ne_zero_iff _ (flatten n).injective).mpr hy))

theorem frozenSymbol_inverse_smooth (h : EllipticAt A x) {y : Euclidean n} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ (frozenSymbol A x z).inverse) y :=
  (frozenSymbol_invertible h hy).contDiffAt_map_inverse.comp y (frozenSymbol_smooth A x).contDiffAt

end ANNS.EllipticLocal
