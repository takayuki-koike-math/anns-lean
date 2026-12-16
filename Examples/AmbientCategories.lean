import ANNS.ChapterII.LocalDRVectorCurrents
import ANNS.ChapterII.LocalDRAbelianCurrents
import ANNS.ChapterII.FlatTransportSupported

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
open SheafModules LocalDeRham
open scoped ContDiff Manifold

universe u

example (X : TopCat.{u}) (R : Type u) [Ring R] :
    SheafOfModules.{u} (ConstantRing.ring X R) ≌
      Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) :=
  ConstantRing.moduleEquivalence X R

example (X : TopCat.{u}) :
    (toTopSheaf (FunctionRegularity.integers X).sheaf).IsEquivalence :=
  ConstantRing.forgetEquivalence X

example (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (S : Supports X) (q : ℕ) :
    cohomologyWithSupports R S q ⋙ AbelianSupports.under R ⊤ ≅
      toTopSheaf R ⋙ AbelianSupports.H S q :=
  AbelianSupports.supported_comparison S R q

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

-- Complex vector spaces and their linear comparisons.
example (q : ℕ) (x : CompactDeRham c hc A q) :
    LocalDeRham.Vector.compactCurrents c hc A O K q
      ((LocalDeRham.Vector.compactForms c hc A q).symm x) =
    formula73 c hc A O K q x :=
  LocalDeRham.Vector.integration_73 c hc A O K q x

-- On the additive side start with the very same local system as in the Čech comparison.
attribute [local instance] OrderedCech.Comparison.enough OrderedCech.has_ext

example (q : ℕ) (z : (AbelianSupports.H (Supports.compact M) q).obj
    (OrderedCech.Parallel.sheaf c hc A)) :
    example_3_73_abelian_currents c hc A O K q z =
      formula73 c hc A O K q (example_3_73_abelian c hc A q z) :=
  abelian_integration c hc A O K q z
