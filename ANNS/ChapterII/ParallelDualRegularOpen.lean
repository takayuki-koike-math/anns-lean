module

public import ANNS.ChapterII.ParallelDualRegular

/-! # ANNS II.3.65, II.3.73, II.3.83. Naturality of integration on every open set, for independently chosen exhaustions. -/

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
attribute [local instance] currentInst1 currentInst2 currentInst3 currentInst4 currentInst5 currentInst6 currentInst7 currentInst8 currentInst9 currentInst10 currentInst11 currentInst12 currentInst13 currentInst14 currentInst15 currentInst16 currentInst17 currentInst18
variable {p q : ℕ} (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)
    (O' : OrientedAtlasIntegral.OrientedCover D.chart)
    (ho : SameOrientation hc hd A D)
open NativeRegularCurrent

include ho

theorem regular_open (K L : CompactExhaustion M) (U : Opens M)
    (α : Open.Space A U p) (f : (D.formCover (Fin q)).OpenTestSpace U) :
    openCurrent A b μ O K U α (openTest P hc hd A D U q f) =
      openCurrent D b μ O' L U (term P hc hd A D p U α) f := by
  obtain ⟨R,hR,hf⟩ := f.property
  have hs : (openTest P hc hd A D U q f).val ∈ (A.formCover (Fin q)).supported R :=
    test_supported P hc hd A D f.val R hf
  refine (openValue_eq_extension A b μ O K U α (openTest P hc hd A D U q f) R hR hs).trans ?_
  let β := Open.compactExtension A U R hR p α
  let g := (D.formCover (Fin q)).openToGlobal K U f
  refine (regular P hc hd A D b μ O O' ho K β g).trans ?_
  rw [openCurrent_apply D b μ O' L U _ f R hR hf,
    regularLM_apply D b μ O' K _ g R (show g.val ∈ (D.formCover (Fin q)).supported R from hf)]
  apply integral_congr_on_support D b μ O' _ _ f.val R hf
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [map_forms P hc hd A D p β x v,term_eval P hc hd A D α (hR hx) v]
  rw [show β.val x = α.val x from Open.compactExtension_on A U R hR p α hx]

end ANNS.ChapterII.LocalDeRham.LinearPull
