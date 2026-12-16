module

public import ANNS.ChapterII.FlatSignAll
public import ANNS.ChapterII.CechSignTransport

/-! # ANNS II.3.65, II.3.83 and A.1.5. Agreement on the parallel edge for any cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)

open OrderedCech.Parallel
variable (hu : iSup U = ⊤)

def pull (m : ℕ) (z : Z c hc A U m) :=
  cm U (parallelIso c hc A).inv m (bundleCochains c hc A U m z.val)

theorem pull_closed (m : ℕ) (z : Z c hc A U m) :
    d (CechSign.ab (flatSheaf c hc A)) U m (pull c hc A U m z) = 0 := by
  unfold pull
  erw [d_cm,isClosed,map_zero]

theorem pull_entry (m : ℕ) (z : Z c hc A U m) :
    (parallelTotalCycle c hc A U m z).val =
      entry c hc A U 0 m (CechSign.push U (forms c hc A).ι m (pull c hc A U m z)) := by
  apply congrArg (FirstQuadrant.single (Terms c hc A U) m 0)
  funext t
  let f := parallelSections c hc A (intersection U t)
  exact congrArg Subtype.val
    (f.apply_symm_apply (bundleCochains c hc A U m z.val t)).symm

/-- No acyclicity of intersections is required. The Čech class is mapped
to the total complex by the inclusion of the parallel sections. -/
theorem parallel_edge (m : ℕ) (z : Z c hc A U m) :
    globalTotalEquiv c hc A U hu m
        (example_3_83 c hc A m (kappa (sheaf c hc A) m hu (classes c hc A U m z))) =
      totalClass c hc A U m (parallelTotalCycle c hc A U m z) := by
  change globalTotalEquiv c hc A U hu m
    (example_3_65_forms c hc A m ((Underlying.via _ (parallelIso c hc A) m).symm
      (kappa (sheaf c hc A) m hu (cl _ (isClosed c hc A U m z))))) = _
  rw [CechSign.via_iso_inv,cl_cm]
  exact total_formula c hc A U hu m _ (pull_closed c hc A U m z) _ (pull_entry c hc A U m z)

end ANNS.ChapterII.LocalDeRham.Descent
