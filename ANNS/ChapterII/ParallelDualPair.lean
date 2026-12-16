module

public import ANNS.ChapterII.ParallelDualFiber

/-! # ANNS II.3.65, II.3.73, II.3.83. Pointwise evaluation of the transpose on arbitrary tangent tuples. -/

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




local notation "V" => (Fin r → ℂ)
local notation "W" => (Fin s → ℂ)
local notation "T" => (TangentSpace 𝓘(ℝ,E))

def testValue (p : ℕ) (η : BundleConnection.Forms A p) (x : M) :
    (T x) [⋀^Fin p]→L[ℝ] StrongDual ℂ V := (A.formCover (Fin p)).glue η x

omit [T2Space M] [SigmaCompactSpace M] in
theorem dualForms_pair (p : ℕ) (η : BundleConnection.Forms D p)
    (x : M) (v : Fin p → T x) (w : V) :
    testValue hc A p (dualForms P hc hd A D p η) x v w =
      testValue hd D p η x v (P.val x w) := by
  let a := testValue hc A p (dualForms P hc hd A D p η) x
  let b := testValue hd D p η x
  have h : a = (formEquiv (T x) (Fin p) r).symm
      (Rect.action (T x) p (dualMatrix (P.val x)).toContinuousLinearMap (formEquiv (T x) (Fin p) s b)) :=
    dualForms_value P hc hd A D p η x
  change a v w = b v _
  rw [h]
  change (coordinates r).symm (dualMatrix (P.val x) (coordinates s (b v))) w = _
  rw [dualMatrix_apply,ContinuousLinearEquiv.symm_apply_apply]

end ANNS.ChapterII.LocalDeRham.LinearPull
