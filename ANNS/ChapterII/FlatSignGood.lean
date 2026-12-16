module

public import ANNS.ChapterII.FlatSignEdge

/-! # ANNS II.3.65, II.3.83 and A.1.5. Agreement with the good-cover comparison, without triangulability. -/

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

variable (hU : ∀ q (t : Fin (q+1) → ι), (intersection U t : Set M).Nonempty →
    ContractibleSpace (intersection U t))

theorem compare_total (m : ℕ) (z : ParallelCohomology c hc A U m) :
    globalTotalEquiv c hc A U hu m
        (example_3_83 c hc A m (kappa (sheaf c hc A) m hu (parallelEquiv c hc A U m z))) =
      goodTotal c hc A U hU m z := by
  obtain ⟨t,rfl⟩ := (OrderedCech.Parallel.D c hc A U m).mkQ_surjective z
  exact parallel_edge c hc A U hu m t

/-- For every good cover, the composite of the Čech comparison with
the resolution is the inverse of the comparison by the signed double complex. -/
theorem example_3_83_good_compare (m : ℕ)
    (z : OrderedCech.Comparison.Hc (sheaf c hc A) U m) :
    example_3_83 c hc A m (kappa (sheaf c hc A) m hu z) =
      (goodComparison c hc A U hU hu m).symm z := by
  obtain ⟨t,rfl⟩ := (parallelEquiv c hc A U m).surjective z
  apply (globalTotalEquiv c hc A U hu m).injective
  rw [compare_total c hc A U hu hU,goodComparison,AddEquiv.symm_trans_apply,
    AddEquiv.symm_apply_apply]
  exact (LinearEquiv.apply_symm_apply (globalTotalEquiv c hc A U hu m) _).symm

include hU in
theorem kappa_good_bijective (m : ℕ) :
    Function.Bijective (kappa (sheaf c hc A) m hu) := by
  let e := (goodComparison c hc A U hU hu m).symm.trans (example_3_83 c hc A m).symm
  have he : ⇑(kappa (sheaf c hc A) m hu) = ⇑e := by
    funext z
    exact (example_3_83 c hc A m).eq_symm_apply.mpr
      (example_3_83_good_compare c hc A U hu hU m z)
  exact he.symm ▸ e.bijective

theorem example_3_83_good_inverse (m : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A m) :
    kappa (sheaf c hc A) m hu (goodComparison c hc A U hU hu m x) =
      (example_3_83 c hc A m).symm x := by
  apply (example_3_83 c hc A m).injective
  rw [example_3_83_good_compare c hc A U hu hU,AddEquiv.symm_apply_apply,
    AddEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham.Descent
