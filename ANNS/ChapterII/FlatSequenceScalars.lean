module

public import ANNS.ChapterII.FlatSequenceMap
public import ANNS.ChapterII.FlatSequenceLinear

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Complex scalar action and its naturality on the coefficient sequence. -/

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

attribute [local instance] primalCyclesGroup primalCyclesModule

def scale (k : ℂ) : Rect.Hom c c id r r := k • Rect.Hom.identity hc

omit [T2Space M] [SigmaCompactSpace M] [ContinuousSMul B (Fin r → ℂ)] in
theorem scale_apply (k : ℂ) (x : M) (v : Fin r → ℂ) :
    (scale (r := r) hc k).val x v = k • v :=
  congrArg (k • ·) (Rect.Hom.identity_apply hc x v)

theorem coefficient_scale (k : ℂ) :
    coefficient P hc hd A D ≫ coefficient (scale hd k) hd hd D D =
      coefficient (scale hc k) hc hc A A ≫ coefficient P hc hd A D := by
  ext U z
  apply value_ext hd D (U := U.unop)
  intro x hx
  change value hd D U.unop x ((coefficient (scale hd k) hd hd D D).hom.app U
    ((coefficient P hc hd A D).hom.app U z)) =
    value hd D U.unop x ((coefficient P hc hd A D).hom.app U
      ((coefficient (scale hc k) hc hc A A).hom.app U z))
  rw [coefficient_value _ _ _ _ _ _ hx,coefficient_value _ _ _ _ _ _ hx,
    coefficient_value _ _ _ _ _ _ hx,coefficient_value _ _ _ _ _ _ hx,
    scale_apply,scale_apply,map_smul]

theorem map_scale (k : ℂ) (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    map (scale hc k) hc hc A A q x = k • x := by
  have h := (ordinaryLinear (f := 𝟙 M) hc hc A A contMDiff_id q).map_smul k (Rect.Hom.identity hc)
  exact (DFunLike.congr_fun h x).trans
    (congrArg (k • ·) (ordinaryH_id hc A q x))

end ANNS.ChapterII.LocalDeRham.LinearPull
