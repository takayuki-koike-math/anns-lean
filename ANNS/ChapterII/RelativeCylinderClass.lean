module

public import ANNS.ChapterII.RelativeCylinder

/-! # ANNS II.3.73–74. The suspension and its inverse on representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open CompactMV
namespace Relative

variable {U V : Opens M}

open FlatCylinder
open CousinData
attribute [local instance] FlatMaps.charts FlatMaps.smooth
local notation "π₀" => (FlatMaps.projection ℝ M)
local notation "C₀" => (Cocycle.pullback c π₀)
local notation "c₀" => (Cocycle.pullback_isFlat c π₀ hc)
local notation "D₀" => (FlatCylinder.product c hc A)
local notation "X₀" => (TopCat.of (ℝ × M))

open NonnegativeCohomology CompactCylinder
local notation "S₀" => (FlatCylinder.supported c hc A Set.univ)
local notation "S₁" => (FlatCylinder.supported C₀ c₀ D₀ (strip M))
local notation "d₀" => (FlatCylinder.compactD c hc A Set.univ)
local notation "d₁" => (FlatCylinder.compactD C₀ c₀ D₀ (strip M))
local notation "s₀" => (FlatCylinder.compactD_square c hc A Set.univ)
local notation "s₁" => (FlatCylinder.compactD_square C₀ c₀ D₀ (strip M))

def baseClass (q : ℕ) (α : cycles (C := fun i ↦ ↥(S₀ i)) d₀ q) :
    (Hc M q).obj (flatSheaf c hc A) :=
  (allPrimal c hc A q).symm (ShiftedCompactQuotient.mk (C := fun i ↦ ↥(S₀ i)) d₀ s₀ q α)

def stripClass (q : ℕ) (η : cycles (C := fun i ↦ ↥(S₁ i)) d₁ q) :
    (Hs (withinOpen (strip M)) q).obj (flatSheaf (M := X₀) C₀ c₀ D₀) :=
  (stripPrimal c hc A q).symm (ShiftedCompactQuotient.mk (C := fun i ↦ ↥(S₁ i)) d₁ s₁ q η)

theorem suspension_class (q : ℕ) (η : cycles (C := fun i ↦ ↥(S₁ i)) d₁ (q+1)) :
    suspension c hc A q (stripClass c hc A (q+1) η) =
      baseClass c hc A q (ShiftedCompactQuotient.lower (C := fun i ↦ ↥(S₀ i))
        (D := fun i ↦ ↥(S₁ i)) d₀ d₁ (push c hc A) (fun _ ↦ push_d c hc A) q η) := by
  unfold suspension stripClass
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact congrArg (allPrimal c hc A q).symm (compactCylinderEquiv_class c hc A η)

theorem suspension_inverse_class (q : ℕ) (α : cycles (C := fun i ↦ ↥(S₀ i)) d₀ q) :
    (suspension c hc A q).symm (baseClass c hc A q α) =
      stripClass c hc A (q+1) (ShiftedCompactQuotient.raise (C := fun i ↦ ↥(S₀ i))
        (D := fun i ↦ ↥(S₁ i)) d₀ d₁ (insertLM c hc A unitKernel)
          (fun _ ↦ d_insert c hc A unitKernel) q α) := by
  apply (stripPrimal c hc A (q+1)).injective
  rw [suspension_symm_apply,baseClass,stripClass,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact compactCylinderEquiv_symm_class c hc A α

end Relative

end ANNS.ChapterII.LocalDeRham
