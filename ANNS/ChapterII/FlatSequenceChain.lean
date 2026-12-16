module

public import ANNS.ChapterII.FlatSequenceOrdinary

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The actual coefficient morphism on the sheaves of de Rham forms. -/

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


abbrev alongId := diagram (f := 𝟙 M) P hc hd A D contMDiff_id

def formChain : (forms c hc A).abComplex ⟶ (forms d hd D).abComplex where
  f n := (alongId P hc hd A D).term n
  comm' := by
    intro i j hij
    obtain rfl : i+1 = j := hij
    exact ((alongId P hc hd A D).term_d i).symm

abbrev formAug : Parallel.sheaf c hc A ⟶ (forms c hc A).abComplex.X 0 :=
  (parallelIso c hc A).inv ≫ (forms c hc A).aug

theorem formChain_aug :
    formAug hc A ≫ (formChain P hc hd A D).f 0 =
      coefficient P hc hd A D ≫ formAug hd D := by
  have e : coefficient P hc hd A D = (parallelIso c hc A).inv ≫
      (show (forms c hc A).flat ⟶ (forms d hd D).flat from (alongId P hc hd A D).coefficient) ≫
      (parallelIso d hd D).hom := underlying_arrow (f := 𝟙 M) P hc hd A D contMDiff_id
  rw [e,formAug,formAug,Category.assoc,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
  exact congrArg (fun t ↦ (parallelIso c hc A).inv ≫ t)
    (show (forms c hc A).aug ≫ (formChain P hc hd A D).f 0 =
      (show (forms c hc A).flat ⟶ (forms d hd D).flat from (alongId P hc hd A D).coefficient) ≫
      (forms d hd D).aug from (alongId P hc hd A D).coefficient_square)

end ANNS.ChapterII.LocalDeRham.LinearPull
