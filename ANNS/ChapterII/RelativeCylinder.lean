module

public import ANNS.ChapterII.RelativePrimal

/-! # ANNS II.3.73–74. The compact suspension isomorphism of I.8.46 in derived sheaf cohomology. -/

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

def strip (M : TopCat.{0}) : Opens (TopCat.of (ℝ × M)) :=
  ⟨Set.prod (Set.Ioo (0:ℝ) 1) (Set.univ : Set M),isOpen_Ioo.prod isOpen_univ⟩

def allPrimal (q : ℕ) : (Hc M q).obj (flatSheaf c hc A) ≃ₗ[ℂ]
    FlatCylinder.CompactH c hc A Set.univ q :=
  (example_3_73_forms c hc A q).trans
    ((topForms c hc A q).symm.trans (primal c hc A ⊤ q))

def stripPrimal (q : ℕ) :
    (Hs (withinOpen (strip M)) q).obj (flatSheaf (M := X₀) C₀ c₀ D₀) ≃ₗ[ℂ]
      FlatCylinder.CompactH C₀ c₀ D₀ (strip M) q :=
  sheafPrimal (M := X₀) C₀ c₀ D₀ (strip M) q

/-- The possibly nontrivial local system is pulled back along the projection.
The support condition on the left requires the entire support to lie in the open strip. -/
def suspension (q : ℕ) :
    (Hs (withinOpen (strip M)) (q+1)).obj (flatSheaf (M := X₀) C₀ c₀ D₀) ≃ₗ[ℂ]
      (Hc M q).obj (flatSheaf c hc A) :=
  (stripPrimal c hc A (q+1)).trans
    ((compactCylinderEquiv c hc A q).trans (allPrimal c hc A q).symm)

theorem suspension_apply (q : ℕ)
    (x : (Hs (withinOpen (strip M)) (q+1)).obj (flatSheaf (M := X₀) C₀ c₀ D₀)) :
    allPrimal c hc A q (suspension c hc A q x) =
      compactCylinderEquiv c hc A q (stripPrimal c hc A (q+1) x) :=
  (allPrimal c hc A q).apply_symm_apply _

theorem suspension_symm_apply (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    stripPrimal c hc A (q+1) ((suspension c hc A q).symm x) =
      (compactCylinderEquiv c hc A q).symm (allPrimal c hc A q x) :=
  (stripPrimal c hc A (q+1)).apply_symm_apply _

end Relative

end ANNS.ChapterII.LocalDeRham
