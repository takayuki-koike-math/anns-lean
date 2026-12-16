module

public import ANNS.ChapterII.ParallelDualCompactSquare
public import ANNS.ChapterII.LocalDRIntegrationClass
public import ANNS.ChapterII.LocalDRTransposeInteger

/-! # ANNS II.3.65, II.3.73, II.3.83. Naturality of the compact-support comparison under rectangular parallel maps. -/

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



def onCompactCycle (q : ℕ) (z : ClosedCompact hc A q) : ClosedCompact hd D q :=
  ⟨compactMap P hc hd A D q z.val,by
    change compactD d hd D q (compactMap P hc hd A D q z.val) = 0
    refine (compactForms_d (f := 𝟙 M) P hc hd A D contMDiff_id isProperMap_id q z.val).symm.trans ?_
    rw [z.property,map_zero]⟩

def currentCompact (q : ℕ) : CompactGeometric c hc A q →ₗ[ℂ] CompactGeometric d hd D q :=
  (HomologicalComplex.homologyMap (compactCurrentMap P hc hd A D n) q).hom

include ho in
theorem compact_current_class (L : CompactExhaustion M) (q : ℕ) (z : ClosedCompact hc A q) :
    currentCompact P hc hd A D q (formula73 c hc A O K q (Supported.classOf c hc A q z)) =
      formula73 d hd D O' L q (Supported.classOf d hd D q (onCompactCycle P hc hd A D q z)) := by
  rw [Supported.formula73_representative,Supported.formula73_representative]
  exact Transpose.integer_class (compactCurrentMap P hc hd A D n) q
    (Supported.integrateCycle c hc A O K q z)
    (Supported.integrateCycle d hd D O' L q (onCompactCycle P hc hd A D q z))
    (compact_integrate P hc hd A D O O' ho K L q z.val)

include ho in
theorem compact_current_formula (L : CompactExhaustion M) (q : ℕ) (x : CompactDeRham c hc A q) :
    currentCompact P hc hd A D q (formula73 c hc A O K q x) =
      formula73 d hd D O' L q (mapCompact P hc hd A D q x) := by
  obtain ⟨z,rfl⟩ := Supported.classOf_surjective c hc A q x
  exact compact_current_class P hc hd A D O O' ho K L q z

end ANNS.ChapterII.LocalDeRham.LinearPull
