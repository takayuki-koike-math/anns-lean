module

public import ANNS.ChapterII.OpenMVForms

/-! # ANNS II.3.65–67. The first two maps are exactly the maps of I.8.53. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open Diagram
open NativeOpenFlat
set_option maxRecDepth 4096
variable {U V W : Opens M}

theorem forms_diagonal (h : U ⊔ V = ⊤) (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    diagonalOnQuotients c hc A U V q (whole c hc A (U ⊔ V) h q x) =
      (localForms c hc A U q (globalRes U q x),localForms c hc A V q (globalRes V q x)) := by
  rw [diagonalOnQuotients_apply,whole_apply,cohomologyRestriction_comp,
    cohomologyRestriction_comp,forms_global,forms_global]

theorem forms_difference (U V : Opens M) (q : ℕ)
    (x : SheafH c hc A U q) (y : SheafH c hc A V q) :
    differenceOnQuotients c hc A U V q (localForms c hc A U q x,localForms c hc A V q y) =
      localForms c hc A (U ⊓ V) q (localRes inf_le_left q x - localRes inf_le_right q y) := by
  rw [differenceOnQuotients_apply,map_sub,forms_restrict,forms_restrict]

theorem connecting_cycle (U V : Opens M) (q : ℕ)
    (a : cycles c hc A (U ⊓ V) q)
    (b : Open.Space A U q × Open.Space A V q) (z : cycles c hc A (U ⊔ V) (q+1))
    (hb : Open.difference A U V q b = a.val)
    (hz : Open.diagonal A U V (q+1) z.val = pairD c hc A U V q b) :
    connectingOnQuotients c hc A U V q
      (NonnegativeCohomology.classOf (d c hc A (U ⊓ V)) (d_square c hc A (U ⊓ V)) q a) =
    NonnegativeCohomology.classOf (d c hc A (U ⊔ V)) (d_square c hc A (U ⊔ V)) (q+1) z := by
  rw [← homologyEquiv_homologyClass c hc A (U ⊓ V) q a,
    ← homologyEquiv_homologyClass c hc A (U ⊔ V) (q+1) z]
  change homologyEquiv c hc A (U ⊔ V) (q+1)
    ((connecting c hc A U V q).hom ((homologyEquiv c hc A (U ⊓ V) q).symm
      (homologyEquiv c hc A (U ⊓ V) q (homologyClass c hc A (U ⊓ V) q a)))) = _
  rw [LinearEquiv.symm_apply_apply,connecting_homologyClass c hc A U V q a b z hb hz]

end ANNS.ChapterII.LocalDeRham.OpenFlat
