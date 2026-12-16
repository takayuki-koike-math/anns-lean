module

public import ANNS.ChapterII.FlatChernPower

/-! # ANNS II.3.86–88. The tensor-power criterion also detects flat smooth bundles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext
namespace Smooth
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]


def tensorPower (P : Presented E X) (n : ℕ) : Presented E X := by
  refine ⟨powerBundle P.val n,?_⟩
  intro i j
  have h : ContDiff ℝ ∞ (fun z : ℂ ↦ z ^ n) := contDiff_id.pow n
  exact h.contMDiff.comp (P.property i j)

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem smooth_power (P : Presented E X) (n : ℕ) :
    smoothBundleClass (tensorPower E P n) = n • smoothBundleClass P := by
  apply (forgetAddEquiv E X).injective
  rw [map_nsmul,forgetAddEquiv_apply,forgetAddEquiv_apply]
  exact bundleClass_power P.val n

theorem power_trivial (P : Presented E X) (n : ℕ) :
    Isomorphic (tensorPower E P n) (product E X) ↔ n • smoothBundleClass P = 0 := by
  rw [← smoothChern_zero_iff_product,smooth_power,AddEquiv.map_eq_zero_iff]

theorem flat_iff_power [Module.Finite ℤ (IntegralSingularHomology X 1)] (P : Presented E X) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, Isomorphic P (fromFlat E F)) ↔
      ∃ n : ℕ, 0 < n ∧ Isomorphic (tensorPower E P n) (product E X) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  refine (exists_congr fun F ↦ isomorphic_iff P (fromFlat E F)).trans ?_
  refine (ContinuousAtlas.flat_iff_power (SingularEdge.lc_of_charted E X) P.val).trans ?_
  exact exists_congr fun n ↦ and_congr_right fun _ ↦
    (isomorphic_iff (tensorPower E P n) (product E X)).symm

theorem flat_iff_torsion [Module.Finite ℤ (IntegralSingularHomology X 1)] (P : Presented E X) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, Isomorphic P (fromFlat E F)) ↔
      smoothBundleClass P ∈ Submodule.torsion ℤ (Classes E X) := by
  simp only [flat_iff_power E,power_trivial]
  exact (torsion_iff_finite_order _).symm

end Smooth

end ANNS.ChapterII.ContinuousAtlas
