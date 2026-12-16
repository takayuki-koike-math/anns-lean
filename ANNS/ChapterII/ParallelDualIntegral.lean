module

public import ANNS.ChapterII.ParallelDualPair
public import ANNS.ChapterII.ParallelDualTransfer
public import ANNS.ChapterII.ParallelDualInstances
public import ANNS.ChapterII.LocalDRPairingSupport

/-! # ANNS II.3.65, II.3.73, II.3.83. Change coefficients inside the integral with either form compactly supported. -/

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

open MeasureTheory
attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4
    currentInst10 currentInst11 currentInst12 currentInst13
variable {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart)


/-- The bases of the two coefficient atlases induce the same orientation. -/
def SameOrientation : Prop :=
  ∀ i j y, y ∈ ((A.chart i).symm.trans (D.chart j)).source →
    0 < (fderiv ℝ ((A.chart i).symm.trans (D.chart j)) y).det

omit [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] in
theorem test_supported (η : BundleConnection.Forms D q) (R : Compacts M)
    (hη : η ∈ (D.formCover (Fin q)).supported R) :
    dualForms P hc hd A D q η ∈ (A.formCover (Fin q)).supported R :=
  Fiberwise.preserves (D.formCover (Fin q)) (A.formCover (Fin q))
    (dualForms P hc hd A D q) (transposeFiber (E := E) P hc hd q)
    (dualForms_value P hc hd A D q) R hη

theorem integral (ho : SameOrientation hc hd A D)
    (α : BundleConnection.Primal.Forms A p) (η : BundleConnection.Forms D q) (R : Compacts M)
    (hs : (∀ x ∉ R, α.val x = 0) ∨ η ∈ (D.formCover (Fin q)).supported R) :
    A.coefficientCover.formIntegral b α.val
      ((A.formCover (Fin q)).glue (dualForms P hc hd A D q η)) μ O R =
    D.coefficientCover.formIntegral b (formMap P hc hd A D p α).val
      ((D.formCover (Fin q)).glue η) μ O' R := by
  let u := dualForms P hc hd A D q η
  let β := formMap P hc hd A D p α
  refine transfer_integral A.coefficientCover D.coefficientCover b α.val
    ((A.formCover (Fin q)).glue u) β.val ((D.formCover (Fin q)).glue η) ?_ μ O O' R
    (A.coefficientCover.pairedFormCoefficients_locallyIntegrable b α.val
      ((A.formCover (Fin q)).glue u) μ (NativeRegularCurrent.locallyIntegrable A μ α)
      (fun k ↦ (BundleConnection.coordinate_smooth A u k).continuousOn))
    (D.coefficientCover.pairedFormCoefficients_locallyIntegrable b β.val
      ((D.formCover (Fin q)).glue η) μ (NativeRegularCurrent.locallyIntegrable D μ β)
      (fun k ↦ (BundleConnection.coordinate_smooth D η k).continuousOn)) ?_ ?_ ho
  · intro x v w
    refine (dualForms_pair P hc hd A D q η x w (α.val x v)).trans ?_
    exact congrArg (testValue hd D q η x w) (map_forms P hc hd A D p α x v).symm
  · rcases hs with h|h
    · exact SupportedPairing.supported A b α R h u
    · exact A.coefficientCover.pairedFormCoefficients_supported b _ _ R
        (test_supported P hc hd A D η R h)
  · rcases hs with h|h
    · apply SupportedPairing.supported D b β R _ η
      intro x hx
      apply ContinuousAlternatingMap.ext
      intro v
      refine (map_forms P hc hd A D p α x v).trans ?_
      rw [h x hx]
      exact map_zero (P.val x)
    · exact D.coefficientCover.pairedFormCoefficients_supported b _ _ R h

end ANNS.ChapterII.LocalDeRham.LinearPull
