import ANNS.ChapterII.RestrictCoeffsIdentity
import ANNS.ChapterII.RestrictCoeffsOrdinaryComp
import ANNS.ChapterII.RestrictCoeffsUnderlying
import ANNS.ChapterII.LocalScalarsCurrents

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open SheafModules SheafModules.Restriction
universe u

section
variable {X : TopCat.{u}} {R S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : R ⟶ S) (Φ : Supports X) (F : SheafOfModules.{u} S)

example : definition_3_48 (gamma R Φ) ((Restriction.change α).obj F) ↔
    definition_3_48 (gamma S Φ) F := Restriction.acyclic_iff α Φ F

example (q : ℕ) (x : (sheafCohomology X S ⊤ q).obj F) :
    Underlying.compare ((Restriction.change α).obj F) q
        ((Restriction.ordinary α ⊤ q).hom.app F x) =
      Underlying.compare F q x := Restriction.underlying α F q x

end

open LocalDeRham
open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

-- This is the same coefficient sheaf, now considered as a module over
-- the sheaf of locally constant integers. The values in the fibers are still complex.
example (q : ℕ) (x : CompactDeRham c hc A q) :
    SubringCoeffs.compactCurrents c hc A O K (Int.castRingHom ℂ).range q
        ((SubringCoeffs.compactForms c hc A (Int.castRingHom ℂ).range q).symm x) =
      formula73 c hc A O K q x :=
  SubringCoeffs.formula_73 c hc A O K _ q x
