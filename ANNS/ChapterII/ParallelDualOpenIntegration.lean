module

public import ANNS.ChapterII.ParallelDualRegularOpen
public import ANNS.ChapterII.ParallelDualRestriction
public import ANNS.ChapterII.LocalDRCurrents

/-! # ANNS II.3.65, II.3.73, II.3.83. Commutation with the integration sheaf morphism in every degree. -/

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



open NativeGeometricCurrents
include ho in
theorem integrate_open (L : CompactExhaustion M) (U : Opens M) (q : ℕ) (α : Open.Space A U q) :
    (localCurrentMap P hc hd A D U n).f q
        (geometricIntegration c hc A O K U q α) =
      geometricIntegration d hd D O' L U q (term P hc hd A D q U α) := by
  by_cases hq : q ≤ n
  · have h : q+(n-q)=n := by omega
    apply (objectEquiv D ΓD hΓD n U (n-q) q (by omega)).injective
    refine (integerMap_object (openTestD D ΓD U) (openTestD A ΓA U)
      (openTestD_comp D ΓD hΓD U) (openTestD_comp A ΓA hΓA U)
      (openTest P hc hd A D U) (openTest_d P hc hd A D U) n (n-q) q (by omega)
      (geometricIntegration c hc A O K U q α)).trans ?_
    refine Eq.trans ?_ (geometricIntegration_object d hd D O' L U q (n-q) h _).symm
    apply ContinuousLinearMap.ext
    intro η
    change objectEquiv A ΓA hΓA n U (n-q) q (by omega) (geometricIntegration c hc A O K U q α)
      (openTest P hc hd A D U (n-q) η) = _
    rw [geometricIntegration_object c hc A O K U q (n-q) h]
    exact regular_open P hc hd A D (orderedBasis n q (n-q) h) volume O O' ho K L U α η
  · exact (space_above D ΓD hΓD n U q (by omega)).elim _ _

end ANNS.ChapterII.LocalDeRham.LinearPull
