module

public import ANNS.ChapterII.ParallelDualCompact
public import ANNS.ChapterII.ParallelDualOrdinary
public import ANNS.ChapterII.LocalDRForgetGeometric

/-! # ANNS II.3.65, II.3.73, II.3.83. The signed forgetful map commutes with transposition without any choice of orientation. -/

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



open DualComplex
omit [SigmaCompactSpace M] in
theorem forget_square :
    compactCurrentMap P hc hd A D n ≫ forgetGeometricMap d hd D K =
      forgetGeometricMap c hc A K ≫ lfCurrentMap P hc hd A D K n :=
  Transpose.square (testDifferential D ΓD K) (testDifferential A ΓA K)
    (testDifferential_square D ΓD hΓD K) (testDifferential_square A ΓA hΓA K)
    (fun p ↦ smoothDCLM (p := p) D ΓD) (fun p ↦ smoothDCLM (p := p) A ΓA)
    (smoothDCLM_square_parallel D ΓD hΓD) (smoothDCLM_square_parallel A ΓA hΓA)
    (lfTest P hc hd A D K) (lfTest_d P hc hd A D K)
    (smoothTest P hc hd A D) (smoothTest_d P hc hd A D)
    (testIncl D K) (testIncl_d D ΓD K)
    (testIncl A K) (testIncl_d A ΓA K)
    (fun _ _ ↦ rfl) n

theorem forget_geometric (q : ℕ) (x : CompactGeometric c hc A q) :
    forgetCurrents d hd D K q (currentCompact P hc hd A D q x) =
      current P hc hd A D K q (forgetCurrents c hc A K q x) := by
  have e := congrArg (fun g ↦ HomologicalComplex.homologyMap g (q : ℤ))
    (forget_square P hc hd A D K)
  rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at e
  rw [forgetCurrents_eq_map,forgetCurrents_eq_map]
  exact ConcreteCategory.congr_hom e x

end ANNS.ChapterII.LocalDeRham.LinearPull
