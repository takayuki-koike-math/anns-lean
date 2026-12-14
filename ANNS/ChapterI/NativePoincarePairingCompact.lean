module

public import ANNS.ChapterI.NativeGeneralPoincarePairing
public import ANNS.ChapterI.NativeCompactPoincareSupport
public import ANNS.ChapterI.NativeCompactPoincare
public import ANNS.ChapterI.NativeCompactSupportDual

/-! # The general open-domain pairing agrees with compact Poincare duality

The equality is proved on the original closed representatives using the actual
global/open current integral formula. Thus the general pairing constructed
without duality assumptions is bijective on compact finite-dimensional bases.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance pairingCompactModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance pairingCompactModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance pairingCompactModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance pairingCompactFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance pairingCompactTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance pairingCompactTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance

theorem openPoincarePairing_top_eq_compact (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (x : NativeOpenFlat.Cohomology c hc A ⊤ p)
    (y : c.nativeCompactSupportDeRham hc A q) :
    openPoincarePairing c hc A O K ⊤ p q h x y=
      compactSupportPoincareEquivOfFinite c hc A O K p q h
        (NativeOpenFlat.topCohomologyEquiv c hc A p x) y := by
  refine Quotient.inductionOn x (fun α ↦ ?_)
  refine Quotient.inductionOn y (fun η ↦ ?_)
  change NativeRegularCurrent.openCurrentLM A (orderedBasis n p q h)
    MeasureTheory.volume O K ⊤ α.val η.val=
      compactSupportPoincareEquivOfFinite c hc A O K p q h
        (NativeOpenFlat.topCohomologyEquiv c hc A p
          (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A ⊤) p α))
        (c.nativeCompactSupportClassOf hc A q η)
  rw [NativeOpenFlat.topCohomologyEquiv_classOf,
    compactSupportPoincareEquivOfFinite_integral]
  exact congrArg (fun T : (OpenTests A ⊤ q) →L[ℂ] ℂ ↦ T η.val)
    (NativeRegularCurrent.openCurrent_top A (orderedBasis n p q h)
      MeasureTheory.volume O K α.val)

theorem openPoincarePairing_top_bijective_of_finite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    Function.Bijective (openPoincarePairing c hc A O K ⊤ p q h) := by
  have he : openPoincarePairing c hc A O K ⊤ p q h=
      (compactSupportPoincareEquivOfFinite c hc A O K p q h).toLinearMap.comp
        (NativeOpenFlat.topCohomologyEquiv c hc A p).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    exact openPoincarePairing_top_eq_compact c hc A O K p q h x
  rw [he]
  exact (compactSupportPoincareEquivOfFinite c hc A O K p q h).bijective.comp
    (NativeOpenFlat.topCohomologyEquiv c hc A p).bijective

theorem openPoincarePairing_top_bijective_triangulation {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n) :
    Function.Bijective (openPoincarePairing c hc A O K ⊤ p q h) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact openPoincarePairing_top_bijective_of_finite c hc A O K p q h

end ANNS.NativeFixedIntegration
