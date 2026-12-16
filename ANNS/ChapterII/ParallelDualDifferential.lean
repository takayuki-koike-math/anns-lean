module

public import ANNS.ChapterII.ParallelDualTests

/-! # ANNS II.3.65, II.3.73, II.3.83. Commutation with the test differential, for all supports and open sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open TopCat.Presheaf
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {J L B C : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M C}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
open FlatDualCoefficients
local notation "cᵛ" => c.dualLinearCocycle (r := r) hc
local notation "dᵛ" => d.dualLinearCocycle (r := s) hd
local notation "hcᵛ" => c.dualLinearCocycle_flat (r := r) hc
local notation "hdᵛ" => d.dualLinearCocycle_flat (r := s) hd
local notation "Aᵛ" => c.dualAdaptedCenters hc A
local notation "Dᵛ" => d.dualAdaptedCenters hd D
open Bundle BundleConnection
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536



open FlatBundleCurrents
omit [T2Space M] [SigmaCompactSpace M] in
theorem smoothTest_d (p : ℕ) (η : BundleConnection.Forms D p) :
    smoothDCLM A (c.nativeConnection hc A) (smoothTest P hc hd A D p η) =
      smoothTest P hc hd A D (p+1) (smoothDCLM D (d.nativeConnection hd D) η) :=
  (dualForms_d P hc hd A D p η).symm

omit [SigmaCompactSpace M] in
theorem lfTest_d (K : CompactExhaustion M) (p : ℕ) (η : Tests D K p) :
    testDifferential A (c.nativeConnection hc A) K p (lfTest P hc hd A D K p η) =
      lfTest P hc hd A D K (p+1) (testDifferential D (d.nativeConnection hd D) K p η) :=
  Subtype.ext (dualForms_d P hc hd A D p η.val).symm

omit [SigmaCompactSpace M] in
theorem openTest_d (U : Opens M) (p : ℕ) (η : OpenTests D U p) :
    openTestD A (c.nativeConnection hc A) U p (openTest P hc hd A D U p η) =
      openTest P hc hd A D U (p+1) (openTestD D (d.nativeConnection hd D) U p η) :=
  Subtype.ext (dualForms_d P hc hd A D p η.val).symm

end ANNS.ChapterII.LocalDeRham.LinearPull
