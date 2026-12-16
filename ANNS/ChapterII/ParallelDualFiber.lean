module

public import ANNS.ChapterII.ParallelDualForms
public import ANNS.ChapterII.LocalDRFiberwiseMaps

/-! # ANNS II.3.65, II.3.73, II.3.83. Compute the dual action on test forms on all tangent tuples. -/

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
local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)




def transposeFiber (p : ℕ) (x : M) :
    DualFormBundle.Fiber (E := E) (d.NativeFiber (F := Fin s → ℂ) hd) (Fin p) x →L[ℂ]
      DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x :=
  (formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r).symm.toContinuousLinearMap.comp
    ((Rect.action (TangentSpace 𝓘(ℝ,E) x) p (dualMatrix (P.val x)).toContinuousLinearMap).comp
      (formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) s).toContinuousLinearMap)

omit [T2Space M] [SigmaCompactSpace M] in
theorem dualForms_value (p : ℕ) (η : BundleConnection.Forms D p) (x : M) :
    (A.formCover (Fin p)).glue (dualForms P hc hd A D p η) x =
      transposeFiber (E := E) P hc hd p x ((D.formCover (Fin p)).glue η x) := by
  let a := formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) r
  let b := formEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin p) s
  let L := Rect.action (TangentSpace 𝓘(ℝ,E) x) p (dualMatrix (P.val x)).toContinuousLinearMap
  apply a.injective
  refine Eq.trans ?_ (a.apply_symm_apply (L (b ((D.formCover (Fin p)).glue η x)))).symm
  apply ContinuousAlternatingMap.ext
  intro v
  have ht := congrArg (fun z : BundleConnection.Primal.Forms Aᵛ p ↦ z.val x v)
    (dualForms_primal P hc hd A D p η)
  exact ht.trans (map_forms (dual P hc hd) hdᵛ hcᵛ Dᵛ Aᵛ p (d.toDualPrimalForms hd D η) x v)

end ANNS.ChapterII.LocalDeRham.LinearPull
