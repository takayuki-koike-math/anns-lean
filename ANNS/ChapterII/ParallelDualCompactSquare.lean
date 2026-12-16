module

public import ANNS.ChapterII.ParallelDualOpenIntegration
public import ANNS.ChapterII.ParallelDualForget
public import ANNS.ChapterII.LocalDRCompactIntegration
public import ANNS.ChapterII.FlatSequenceCompactDifferentiate

/-! # ANNS II.3.65, II.3.73, II.3.83. The compact current cochain square, with any compact exhaustions. -/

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
    {n : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,(Fin n → ℝ)) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] [DistribMulAction C (Fin s → ℂ)]
    [SMulCommClass C ℂ (Fin s → ℂ)] [ContinuousSMul C (Fin s → ℂ)]
    (P : Rect.Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := (Fin n → ℝ)) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
open Bundle BundleConnection
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

open FlatBundleCurrents ContinuousDualComplex
local notation "ΓA" => c.nativeConnection hc A
local notation "ΓD" => d.nativeConnection hd D
local notation "hΓA" => c.nativeConnection_parallel hc A
local notation "hΓD" => d.nativeConnection_parallel hd D

attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18
open MeasureTheory NativeFixedIntegration
variable (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart) (ho : SameOrientation hc hd A D)
    (K : CompactExhaustion M)
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule



omit [SigmaCompactSpace M] in
theorem compact_square_current (q : ℕ) (T : (fullComplex c hc A).X q) :
    (DualComplex.restrictMap D ΓD hΓD n).f q ((compactCurrentMap P hc hd A D n).f q T) =
      (localCurrentMap P hc hd A D ⊤ n).f q ((DualComplex.restrictMap A ΓA hΓA n).f q T) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (compact_restrict P hc hd A D n) q) T

include ho in
theorem compact_integrate (L : CompactExhaustion M) (q : ℕ) (α : Forms.compact A q) :
    (compactCurrentMap P hc hd A D n).f q (Supported.integrate c hc A O K q α) =
      Supported.integrate d hd D O' L q (compactMap P hc hd A D q α) := by
  apply (restrictionEquiv d hd D q).injective
  apply Subtype.ext
  refine (compact_square_current P hc hd A D q (Supported.integrate c hc A O K q α)).trans ?_
  rw [Supported.restrictMap]
  refine Eq.trans ?_ (Supported.restrictMap d hd D O' L q (compactMap P hc hd A D q α)).symm
  exact integrate_open P hc hd A D O O' ho K L ⊤ q ((Open.globalEquiv A q).symm α.val)

end ANNS.ChapterII.LocalDeRham.LinearPull
