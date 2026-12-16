module

public import ANNS.ChapterII.FlatSequenceChain
public import ANNS.ChapterII.LocalDRRealChanged

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The map of sheaf complexes on open sets and on ordinary and supported sections. -/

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


def term (n : ℕ) (U : Opens M) : Open.Space A U n →ₗ[ℂ] Open.Space D U n :=
  (alongId P hc hd A D).onOpen n U

omit [T2Space M] [SigmaCompactSpace M] in
theorem term_eval {n : ℕ} {U : Opens M} (z : Open.Space A U n)
    {x : M} (hx : x ∈ U) (v : Fin n → TangentSpace 𝓘(ℝ,E) x) :
    (term P hc hd A D n U z).val x v = P.val x (show Fin r → ℂ from z.val x v) := by
  refine (P.pull_eval hc hd A D (f := 𝟙 M) contMDiff_id
    (U := U) (V := U) (fun _ h ↦ h) z hx v).trans ?_
  change P.val x (show Fin r → ℂ from z.val x (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id x ∘ v)) = _
  simp [mfderiv_id]

open Realized

theorem term_global (n : ℕ) (z : (forms c hc A).P n |>.obj ⊤) :
    (allSections M).map ((formChain P hc hd A D).f n)
        ((ordinaryModel (forms c hc A)).hom.f n z) =
      (ordinaryModel (forms d hd D)).hom.f n ((alongId P hc hd A D).onSections n z) := rfl

theorem term_family (Φ : Supports M) (n : ℕ) (z : (forms c hc A).Term Φ n) :
    (AbelianSupports.Γ Φ).map ((formChain P hc hd A D).f n)
        ((supportedModel (forms c hc A) Φ).hom.f n z) =
      (supportedModel (forms d hd D) Φ).hom.f n
        ((alongId P hc hd A D).onSupport (AbelianSupports.pulls_id Φ) n z) :=
  AbelianSupports.injective Φ ((forms d hd D).abComplex.X n) rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
