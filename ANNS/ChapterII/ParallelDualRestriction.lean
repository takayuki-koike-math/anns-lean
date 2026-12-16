module

public import ANNS.ChapterII.ParallelDualCurrentMaps
public import ANNS.ChapterII.LocalDRTransposeSquare

/-! # ANNS II.3.65, II.3.73, II.3.83. The continuous transpose restricts on arbitrary open sets. -/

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


open NativeGeometricCurrents

omit [SigmaCompactSpace M] in
theorem local_restrict (n : ℕ) (U V : Opens M) (i : U ≤ V) :
    localCurrentMap P hc hd A D V n ≫ restrictionMap D ΓD hΓD n U V i =
      restrictionMap A ΓA hΓA n U V i ≫ localCurrentMap P hc hd A D U n :=
  Transpose.square (openTestD D ΓD U) (openTestD A ΓA U)
    (openTestD_comp D ΓD hΓD U) (openTestD_comp A ΓA hΓA U)
    (openTestD D ΓD V) (openTestD A ΓA V)
    (openTestD_comp D ΓD hΓD V) (openTestD_comp A ΓA hΓA V)
    (openTest P hc hd A D U) (openTest_d P hc hd A D U)
    (openTest P hc hd A D V) (openTest_d P hc hd A D V)
    (fun p ↦ (D.formCover (Fin p)).openInclusion U V i)
    (fun p f ↦ openTestD_inclusion D ΓD U V i p f)
    (fun p ↦ (A.formCover (Fin p)).openInclusion U V i)
    (fun p f ↦ openTestD_inclusion A ΓA U V i p f)
    (fun _ _ ↦ rfl) n

end ANNS.ChapterII.LocalDeRham.LinearPull
