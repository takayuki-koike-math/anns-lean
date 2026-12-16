module

public import ANNS.ChapterII.ParallelDualIntegral
public import ANNS.ChapterII.ParallelDualTests

/-! # ANNS II.3.65, II.3.73, II.3.83. Regular currents and the continuous transpose of the LF test map. -/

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
    (ho : SameOrientation hc hd A D)
open NativeRegularCurrent

include ho


theorem regular (K : CompactExhaustion M) (α : BundleConnection.Primal.Forms A p)
    (f : (D.formCover (Fin q)).TestSpace K) :
    regularLM A b μ O K α (lfTest P hc hd A D K q f) =
      regularLM D b μ O' K (formMap P hc hd A D p α) f := by
  let u := ((D.formCover (Fin q)).openTopEquiv K).symm f
  let R := (D.formCover (Fin q)).openCarrier ⊤ u
  have hf : f.val ∈ (D.formCover (Fin q)).supported R :=
    (D.formCover (Fin q)).openCarrier_supported ⊤ u
  have hs : (lfTest P hc hd A D K q f).val ∈ (A.formCover (Fin q)).supported R :=
    test_supported P hc hd A D f.val R hf
  rw [regularLM_apply A b μ O K α _ R hs, regularLM_apply D b μ O' K _ f R hf]
  exact integral P hc hd A D b μ O O' ho α f.val R (.inr hf)

end ANNS.ChapterII.LocalDeRham.LinearPull
