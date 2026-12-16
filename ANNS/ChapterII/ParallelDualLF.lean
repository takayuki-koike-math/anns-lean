module

public import ANNS.ChapterII.ParallelDualRegular
public import ANNS.ChapterII.ParallelDualCurrentMaps
public import ANNS.ChapterII.LocalDRFormula85
public import ANNS.ChapterII.LocalDRTransposeNatural

/-! # ANNS II.3.65, II.3.73, II.3.83. Transpose of regular current representatives in complementary degrees. -/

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
attribute [local instance] primalCyclesGroup primalCyclesModule



def onCycle (q : ℕ) (z : Closed hc A q) : Closed hd D q :=
  ⟨formMap P hc hd A D q z.val,by
    change FlatPrimalDeRham.d d hd D q (formMap P hc hd A D q z.val) = 0
    refine (globalForms_d (f := 𝟙 M) P hc hd A D contMDiff_id q z.val).symm.trans ?_
    rw [z.property,map_zero]⟩

include ho in
theorem lf_cycle (q p : ℕ) (h : q+p=n) (z : Closed hc A q) :
    transposeCycles (testDifferential D ΓD K) (testDifferential A ΓA K)
      (lfTest P hc hd A D K) (lfTest_d P hc hd A D K) p
      (globalIntegrationCycles c hc A O K q p h z) =
      globalIntegrationCycles d hd D O' K q p h (onCycle P hc hd A D q z) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  change (globalIntegrationCycles c hc A O K q p h z).val (lfTest P hc hd A D K p f) =
    (globalIntegrationCycles d hd D O' K q p h (onCycle P hc hd A D q z)).val f
  rw [globalIntegrationCycles_val,globalIntegrationCycles_val]
  exact regular P hc hd A D (orderedBasis n q p h) volume O O' ho K z.val f

end ANNS.ChapterII.LocalDeRham.LinearPull
