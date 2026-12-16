module

public import ANNS.ChapterII.FrameGaugeOpen
public import ANNS.ChapterII.LocalDRScalarDual

/-! # ANNS II.3.65, II.3.73. The dual coframe and the induced change of fibre coordinates. -/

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


abbrev dual := c.dualLinearCocycle (r := 1) hc
abbrev dualFlat := c.dualLinearCocycle_flat (r := 1) hc

def dualGauge : (dual c hc).LocalFlatGauge ⊤ where
  gauge i x := FlatDualCoefficients.dualGroupMap B 1 (g.gauge i x)
  locally_constant i := (g.locally_constant i).comp (FlatDualCoefficients.dualGroupMap B 1)
  transition i j x hx hi hj := by
    change FlatDualCoefficients.dualGroupMap B 1 (g.gauge i x) *
      FlatDualCoefficients.dualGroupMap B 1 (c.transition i j x) = _
    rw [← map_mul,g.transition i j x hx hi hj]

def formMap (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] (p : ℕ)
    (f : (Fin 1 → ℂ) ≃L[ℂ] (Fin 1 → ℂ)) :
    (T [⋀^Fin p]→L[ℝ] (Fin 1 → ℂ)) ≃L[ℂ] (T [⋀^Fin p]→L[ℝ] (Fin 1 → ℂ)) where
  toEquiv := (f.restrictScalars ℝ).continuousAlternatingMapCongrRight.toEquiv
  map_add' := (f.restrictScalars ℝ).continuousAlternatingMapCongrRight.map_add
  map_smul' z η := by
    apply ContinuousAlternatingMap.ext
    intro v
    exact f.map_smul z (η v)
  continuous_toFun := (f.restrictScalars ℝ).continuousAlternatingMapCongrRight.continuous
  continuous_invFun := (f.restrictScalars ℝ).continuousAlternatingMapCongrRight.symm.continuous

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def dualFiber (p : ℕ) (x : M) :
    DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin 1 → ℂ) hc) (Fin p) x ≃L[ℂ]
      DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x :=
  (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) 1).trans
    ((formMap (TangentSpace 𝓘(ℝ,E) x) p
      ((dualGauge c hc g).nativeEquiv (F := Fin 1 → ℂ) (dualFlat c hc) x)).trans
      ((ScalarPrimalForms.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).trans
        (ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p)).symm))

end ANNS.ChapterII.LocalDeRham.Gauge
