module

public import ANNS.ChapterII.LocalDRFiberwise
public import ANNS.ChapterI.FlatDualDifferential
public import ANNS.ChapterI.NativeIdentityScalarDifferential
public import ANNS.ChapterI.ManifoldCompactDeRham

/-! # ANNS II.3.65, II.3.73. Trivialization on dual-valued smooth tests and on their LF space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

namespace ScalarDual
open BundleConnection

include ht in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)] [ContinuousSMul B (Fin 1 → ℂ)] in
theorem dual_trivial (i j : J) (x : M)
    (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    (c.dualLinearCocycle (r := 1) hc).transition i j x = 1 := by
  rw [c.dualLinearCocycle_transition,ht i j x hi hj,map_one]

def formsEquiv (p : ℕ) :
    BundleConnection.Forms A p ≃ₗ[ℂ] ManifoldDeRham.Space D p :=
  (c.dualPrimalFormsEquiv hc A p).trans
    (scalarFormsEquiv (c.dualLinearCocycle (r := 1) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
      (dual_trivial c hc ht) D p)

theorem formsEquiv_d (p : ℕ) (η : BundleConnection.Forms A p) :
    formsEquiv c hc A ht D (p+1) (smoothD A (c.nativeConnection hc A) η) =
      ManifoldDeRham.d D p (formsEquiv c hc A ht D p η) :=
  (congrArg (scalarFormsEquiv (c.dualLinearCocycle (r := 1) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
      (dual_trivial c hc ht) D (p+1)) (c.toDualPrimalForms_d hc A p η)).trans
    (scalarFormsEquiv_d (c.dualLinearCocycle (r := 1) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
      (dual_trivial c hc ht) D p _)

def fiber (p : ℕ) (x : M) :
    DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin 1 → ℂ) hc) (Fin p) x ≃L[ℂ]
    DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x :=
  (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) 1).trans
    ((ScalarPrimalForms.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).trans
      (ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).symm)

theorem value (p : ℕ) (η : BundleConnection.Forms A p) (x : M) :
    (D.formCover (Fin p)).glue (formsEquiv c hc A ht D p η) x =
      fiber (E := E) c hc p x ((A.formCover (Fin p)).glue η x) := by
  let u := ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)
  apply u.injective
  refine (congrFun (scalarForm_toScalarForm (c.dualLinearCocycle (r := 1) hc) (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)
    (dual_trivial c hc ht) D (c.toDualPrimalForms hc A η)) x).trans ?_
  exact (u.apply_symm_apply _).symm

def smooth (p : ℕ) : BundleConnection.Forms A p ≃L[ℂ] ManifoldDeRham.Space D p :=
  Fiberwise.smoothEquiv (A.formCover (Fin p)) (D.formCover (Fin p))
    (formsEquiv c hc A ht D p) (fiber (E := E) c hc p) (value c hc A ht D p)

def test (K : CompactExhaustion M) (p : ℕ) :
    (A.formCover (Fin p)).TestSpace K ≃L[ℂ] ManifoldCompactDeRham.Space D K p :=
  Fiberwise.tests (A.formCover (Fin p)) (D.formCover (Fin p))
    (formsEquiv c hc A ht D p) (fiber (E := E) c hc p) (value c hc A ht D p) K

end ScalarDual

end ANNS.ChapterII.LocalDeRham
