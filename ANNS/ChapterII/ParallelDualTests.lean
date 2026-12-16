module

public import ANNS.ChapterII.ParallelDualFiber
public import ANNS.ChapterII.LocalDRDualMap
public import ANNS.ChapterII.FrameGaugeCurrents

/-! # ANNS II.3.65, II.3.73, II.3.83. Continuous dual-coefficient maps on all three test spaces. -/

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



def smoothTest (p : ℕ) : BundleConnection.Forms D p →L[ℂ] BundleConnection.Forms A p :=
  Fiberwise.onSmooth (D.formCover (Fin p)) (A.formCover (Fin p))
    (dualForms P hc hd A D p) (transposeFiber (E := E) P hc hd p) (dualForms_value P hc hd A D p)

def lfTest (K : CompactExhaustion M) (p : ℕ) :
    FlatBundleCurrents.Tests D K p →L[ℂ] FlatBundleCurrents.Tests A K p :=
  Fiberwise.onTests (D.formCover (Fin p)) (A.formCover (Fin p))
    (dualForms P hc hd A D p) (transposeFiber (E := E) P hc hd p) (dualForms_value P hc hd A D p) K

def openTest (U : Opens M) (p : ℕ) :
    (D.formCover (Fin p)).OpenTestSpace U →L[ℂ] (A.formCover (Fin p)).OpenTestSpace U :=
  Fiberwise.onOpenTests (D.formCover (Fin p)) (A.formCover (Fin p))
    (dualForms P hc hd A D p) (transposeFiber (E := E) P hc hd p) (dualForms_value P hc hd A D p) U

end ANNS.ChapterII.LocalDeRham.LinearPull
