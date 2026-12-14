module

public import ANNS.ChapterI.FlatBidualCoefficients
public import ANNS.ChapterI.FlatDualAdaptedCover

/-! # Actual primal sections as dual sections of the dual cocycle

The fiber map is evaluation on the original dual fiber. No metric or
conjugation is used to identify a vector with its double dual.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 30000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat) {p : ℕ}

def toBidualSection (α : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p) :
    Section (E := E) (B := (c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p :=
  fun x ↦ (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r).symm (α x)

def fromBidualSection (η : Section (E := E) (B := (c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p) :
    Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p :=
  fun x ↦ FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r (η x)

theorem toBidualSection_evaluation
    (α : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) (ℓ : StrongDual ℂ (c.NativeFiber (F := Fin r → ℂ) hc x)) :
    c.toBidualSection hc α x v (c.dualNativeFiberEquiv hc x ℓ)=ℓ (α x v) :=
  FlatDualCoefficients.coordinates_pairing_evaluation r (α x v) ℓ

theorem toBidualSection_fromBidualSection
    (η : Section (E := E) (B := (c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) p) :
    c.toBidualSection hc (c.fromBidualSection hc η)=η := by
  funext x
  exact (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r).symm_apply_apply (η x)

theorem fromBidualSection_toBidualSection
    (α : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p) :
    c.fromBidualSection hc (c.toBidualSection hc α)=α := by
  funext x
  exact (FlatDualCoefficients.formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r).apply_symm_apply (α x)

end ANNS.CousinData.Cocycle
