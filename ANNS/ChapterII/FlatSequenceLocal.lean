module

public import ANNS.ChapterII.ParallelLinearLocalLift
public import ANNS.ChapterII.FlatSequenceTerm

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Local lifting of all form coefficients in the fiberwise image. -/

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


omit [T2Space M] [SigmaCompactSpace M] in
theorem term_injective (h : ∀ x, Function.Injective (P.val x))
    (n : ℕ) (U : Opens M) : Function.Injective (term P hc hd A D n U) := by
  intro a b hab
  apply Open.ext A
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  apply h x
  rw [← term_eval P hc hd A D a hx v,← term_eval P hc hd A D b hx v,hab]

omit [T2Space M] [SigmaCompactSpace M] in
theorem term_lift {n : ℕ} {U : Opens M} (a : Open.Space D U n)
    (ha : ∀ y ∈ U, ∀ v, (show Fin s → ℂ from a.val y v) ∈ LinearMap.range (P.val y))
    {x : M} (hx : x ∈ U) :
    ∃ (V : Opens M) (_ : x ∈ V) (i : V ≤ U) (b : Open.Space A V n),
      term P hc hd A D n V b = Open.restriction D V U i a := by
  obtain ⟨V,hv,i,W,hw,hr⟩ := Rect.inverse_near P hc hd hx
  have hW := Rect.Hom.raw_smoothOn W hd hc D A (f := id) contMDiff_id
    (U := U) (V := V) (fun _ hy ↦ i hy) a hw
  refine ⟨V,hv,i,Open.pack A V _ hW,?_⟩
  apply Open.ext D
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [term_eval P hc hd A D _ hy v,Open.pack_apply A V _ hW hy,Open.restriction_apply D V U i _ hy]
  change P.val y (W y (show Fin s → ℂ from a.val y (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id y ∘ v))) = _
  rw [mfderiv_id]
  exact hr y hy _ (ha y (i hy) v)

end ANNS.ChapterII.LocalDeRham.LinearPull
