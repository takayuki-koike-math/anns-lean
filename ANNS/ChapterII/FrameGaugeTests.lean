module

public import ANNS.ChapterII.FrameGaugeDual
public import ANNS.ChapterII.FrameGaugeForms

/-! # ANNS II.3.65, II.3.73. The smooth and LF test spaces, using the contragredient of the chosen frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))


local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

namespace Tests
open BundleConnection
local notation "cᵛ" => dual c hc
local notation "hcᵛ" => dualFlat c hc
local notation "Aᵛ" => c.dualAdaptedCenters hc A
local notation "gᵛ" => dualGauge c hc g

def formsEquiv (p : ℕ) :
    BundleConnection.Forms A p ≃ₗ[ℂ] ManifoldDeRham.Space D p :=
  (c.dualPrimalFormsEquiv hc A p).trans (scalarForms cᵛ hcᵛ Aᵛ gᵛ D p)

omit [T2Space M] in
theorem formsEquiv_d (p : ℕ) (η : BundleConnection.Forms A p) :
    formsEquiv c hc A g D (p+1) (smoothD A (c.nativeConnection hc A) η) =
      ManifoldDeRham.d D p (formsEquiv c hc A g D p η) :=
  (congrArg (scalarForms cᵛ hcᵛ Aᵛ gᵛ D (p+1)) (c.toDualPrimalForms_d hc A p η)).trans
    (scalarForms_d cᵛ hcᵛ Aᵛ gᵛ D p (c.toDualPrimalForms hc A η))

omit [T2Space M] in
theorem value (p : ℕ) (η : BundleConnection.Forms A p) (x : M) :
    (D.formCover (Fin p)).glue (formsEquiv c hc A g D p η) x =
      dualFiber (E := E) c hc g p x ((A.formCover (Fin p)).glue η x) := by
  let u := ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)
  apply u.injective
  let w := formMap (TangentSpace 𝓘(ℝ,E) x) p
    ((dualGauge c hc g).nativeEquiv (F := Fin 1 → ℂ) (dualFlat c hc) x)
      (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) 1
        ((A.formCover (Fin p)).glue η x))
  refine Eq.trans ?_ (u.apply_symm_apply (ScalarPrimalForms.formEquiv
    (TangentSpace 𝓘(ℝ,E) x) (Fin p) w)).symm
  apply ContinuousAlternatingMap.ext
  intro v
  exact scalarForms_apply cᵛ hcᵛ Aᵛ gᵛ D p (c.toDualPrimalForms hc A η) x v

def smooth (p : ℕ) : BundleConnection.Forms A p ≃L[ℂ] ManifoldDeRham.Space D p :=
  Fiberwise.smoothEquiv (A.formCover (Fin p)) (D.formCover (Fin p))
    (formsEquiv c hc A g D p) (dualFiber (E := E) c hc g p) (value c hc A g D p)

def test (K : CompactExhaustion M) (p : ℕ) :
    (A.formCover (Fin p)).TestSpace K ≃L[ℂ] ManifoldCompactDeRham.Space D K p :=
  Fiberwise.tests (A.formCover (Fin p)) (D.formCover (Fin p))
    (formsEquiv c hc A g D p) (dualFiber (E := E) c hc g p) (value c hc A g D p) K

end Tests

end ANNS.ChapterII.LocalDeRham.Gauge
