module

public import ANNS.ChapterII.ParallelDualMatrix
public import ANNS.ChapterII.FlatSequenceDifferentiate
public import ANNS.ChapterII.FrameGaugeTests

/-! # ANNS II.3.65, II.3.73, II.3.83. Action of the dual parallel map on the smooth test forms of Chapter I. -/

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



def dualForms (p : ℕ) : BundleConnection.Forms D p →ₗ[ℂ] BundleConnection.Forms A p :=
  (c.dualPrimalFormsEquiv hc A p).symm.toLinearMap.comp
    ((formMap (dual P hc hd) hdᵛ hcᵛ Dᵛ Aᵛ p).comp (d.dualPrimalFormsEquiv hd D p).toLinearMap)

omit [T2Space M] [SigmaCompactSpace M] in
theorem dualForms_primal (p : ℕ) (η : BundleConnection.Forms D p) :
    c.toDualPrimalForms hc A (dualForms P hc hd A D p η) =
      formMap (dual P hc hd) hdᵛ hcᵛ Dᵛ Aᵛ p (d.toDualPrimalForms hd D η) :=
  (c.dualPrimalFormsEquiv hc A p).apply_symm_apply _

omit [T2Space M] [SigmaCompactSpace M] in
theorem dualForms_d (p : ℕ) (η : BundleConnection.Forms D p) :
    dualForms P hc hd A D (p+1) (smoothD D (d.nativeConnection hd D) η) =
      smoothD A (c.nativeConnection hc A) (dualForms P hc hd A D p η) := by
  apply (c.dualPrimalFormsEquiv hc A (p+1)).injective
  change c.toDualPrimalForms hc A _ = c.toDualPrimalForms hc A _
  rw [dualForms_primal,d.toDualPrimalForms_d,c.toDualPrimalForms_d,dualForms_primal]
  exact globalForms_d (f := 𝟙 M) (dual P hc hd) hdᵛ hcᵛ Dᵛ Aᵛ contMDiff_id p
    (d.toDualPrimalForms hd D η)

end ANNS.ChapterII.LocalDeRham.LinearPull
