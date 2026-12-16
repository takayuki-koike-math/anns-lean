module

public import ANNS.ChapterII.ParallelDualInstances
public import ANNS.ChapterII.ParallelDualDifferential

/-! # ANNS II.3.65, II.3.73, II.3.83. Morphisms of the signed integer-graded current complexes by continuous transposition. -/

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

open FlatBundleCurrents ContinuousDualComplex
local notation "ΓA" => c.nativeConnection hc A
local notation "ΓD" => d.nativeConnection hd D
local notation "hΓA" => c.nativeConnection_parallel hc A
local notation "hΓD" => d.nativeConnection_parallel hd D

attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18


def localCurrentMap (U : Opens M) (n : ℕ) :
    NativeGeometricCurrents.complex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U ⟶
    NativeGeometricCurrents.complex D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D) n U :=
  integerMap (openTestD D (d.nativeConnection hd D) U) (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U)
    (openTest P hc hd A D U) (openTest_d P hc hd A D U) n

def compactCurrentMap (n : ℕ) :
    FlatBundleCurrents.compactGeometricComplex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n ⟶
    FlatBundleCurrents.compactGeometricComplex D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D) n :=
  integerMap (fun p ↦ smoothDCLM (p := p) D (d.nativeConnection hd D)) (fun p ↦ smoothDCLM (p := p) A (c.nativeConnection hc A))
    (smoothDCLM_square_parallel D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D))
    (smoothDCLM_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A))
    (smoothTest P hc hd A D) (smoothTest_d P hc hd A D) n

def lfCurrentMap (K : CompactExhaustion M) (n : ℕ) :
    FlatBundleCurrents.geometricComplex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n ⟶
    FlatBundleCurrents.geometricComplex D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D) K n :=
  integerMap (testDifferential D (d.nativeConnection hd D) K) (testDifferential A (c.nativeConnection hc A) K)
    (testDifferential_square D (d.nativeConnection hd D) (d.nativeConnection_parallel hd D) K)
    (testDifferential_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K)
    (lfTest P hc hd A D K) (lfTest_d P hc hd A D K) n

end ANNS.ChapterII.LocalDeRham.LinearPull
