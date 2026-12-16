module

public import ANNS.ChapterII.ParallelDualLF
public import ANNS.ChapterII.LocalDRTransposeIdentify

/-! # ANNS II.3.65, II.3.73, II.3.83. Formula (85) is natural for the transpose, in every degree and for rectangular coefficients. -/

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



def current (q : ℕ) : Geometric c hc A K q →ₗ[ℂ] Geometric d hd D K q :=
  (HomologicalComplex.homologyMap (lfCurrentMap P hc hd A D K n) q).hom

include ho in
theorem current_class (q p : ℕ) (h : q+p=n) (z : Closed hc A q) :
    current P hc hd A D K q (formula85 c hc A O K q (FlatPrimalDeRham.classOf c hc A q z)) =
      formula85 d hd D O' K q (FlatPrimalDeRham.classOf d hd D q (onCycle P hc hd A D q z)) := by
  rw [formula85_apply c hc A O K q p h,formula85_apply d hd D O' K q p h]
  exact Transpose.unsigned_value (testDifferential D ΓD K) (testDifferential A ΓA K)
    (testDifferential_square D ΓD hΓD K) (testDifferential_square A ΓA hΓA K)
    (lfTest P hc hd A D K) (lfTest_d P hc hd A D K) n p q (by omega)
    _ _ _ _ (globalGeometricCohomologyMap_classOf c hc A O K q p h z)
    (globalGeometricCohomologyMap_classOf d hd D O' K q p h (onCycle P hc hd A D q z))
    (lf_cycle P hc hd A D O O' ho K q p h z)

include ho in
theorem current_formula (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    current P hc hd A D K q (formula85 c hc A O K q x) =
      formula85 d hd D O' K q (map P hc hd A D q x) := by
  by_cases hq : q ≤ n
  · obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact current_class P hc hd A D O O' ho K q (n-q) (by omega) z
  · exact (FlatBundleCurrents.geometric_above D ΓD hΓD K n q (by omega)).elim _ _

end ANNS.ChapterII.LocalDeRham.LinearPull
