module

public import ANNS.ChapterII.RelativeTestCompare

/-! # ANNS II.3.73–74. Direct comparison of the two derived connecting homomorphisms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open CompactMV
namespace Relative

variable {U V : Opens M}

theorem sheafTests_apply (U : Opens M) (q : ℕ)
    (x : (groups (Coeff M) U q).obj (flatSheaf c hc A)) :
    fromTests c hc A U q (sheafTests c hc A U q x) = sheafForms c hc A U q x :=
  LinearEquiv.apply_symm_apply _ _

theorem sheafTests_extend (i : U ≤ V) (q : ℕ)
    (x : (groups (Coeff M) U q).obj (flatSheaf c hc A)) :
    sheafTests c hc A V q (extendH (Coeff M) (flatSheaf c hc A) i q x) =
      extendTests c hc A i q (sheafTests c hc A U q x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  apply (fromTests c hc A V q).injective
  rw [fromTests_extend,sheafTests_apply,sheafTests_apply]
  exact (forms c hc A).extend_relative (forms_resolution c hc A) i q x

theorem sheafTests_boundary [LocallyCompactSpace M] (h : U ⊔ V = ⊤) (q : ℕ)
    (x : (groups (Coeff M) (U ⊔ V) q).obj (flatSheaf c hc A)) :
    sheafTests c hc A (U ⊓ V) (q+1)
      (CompactMV.boundary (Coeff M) (flatSheaf c hc A) h q
        (extendH (Coeff M) (flatSheaf c hc A) le_top q x)) =
    testBoundary c hc A U V q (sheafTests c hc A (U ⊔ V) q x) := by
  apply (fromTests c hc A (U ⊓ V) (q+1)).injective
  rw [← test_boundary c hc A h q,sheafTests_apply,sheafTests_apply,← topForms_extend,
    formsBoundary_top]
  let D := forms c hc A
  let k := forms_resolution c hc A
  let y := extendH (Coeff M) (flatSheaf c hc A) le_top q x
  exact (D.connecting_apply k h q y).symm.trans
    (congrArg (D.connecting k h q) (D.extend_relative k le_top q x))

end Relative

end ANNS.ChapterII.LocalDeRham
