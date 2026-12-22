module

public import ANNSUedaBridge.OpenRelation
public import ANNS.ChapterI.FrechetQuotient

/-! # ANNS IV.1.39–41. Topological Leray comparison without separatedness. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions

namespace Panels
variable (D : Panels C)


open scoped ComplexOrder
/-- Use the real convex zero-neighborhood basis and the standard
partial order on the complex scalars. -/
theorem complex_polynormable (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  let _ : LocallyConvexSpace ℂ E :=
    LocallyConvexSpace.ofBasisZero ℂ E _ _ (LocallyConvexSpace.convex_basis_zero ℝ E)
      (fun _ h => convex_of_nonneg_surjective_algebraMap ℂ (R:=ℝ)
        (by
          intro z hz
          obtain ⟨r,hr,he⟩ := RCLike.nonneg_iff_exists_ofReal.mp (show 0 ≤ z from hz)
          exact ⟨r,hr,he⟩) h.2)
  exact LocallyConvexSpace.toPolynormableSpace

/-- The quotient need not be Hausdorff. Its topology nevertheless
comes from seminorms, by the quotient theorem of Chapter I. -/
theorem cohom_convex : PolynormableSpace ℂ D.Cohom := by
  let _ : ContinuousSMul ℝ D.cycles := IsScalarTower.continuousSMul ℂ
  let _ := complex_polynormable ↥D.cycles
  exact (ANNS.Frechet.quotient_withSeminorms
    (PolynormableSpace.withSeminorms ℂ D.cycles) D.boundaries).toPolynormableSpace

abbrev opened := D.along D.whole le_rfl

theorem comparison_continuous :
    let _ := Families.natural (D.whole : Set X)
    Continuous D.comparison :=
  D.opened.germ_continuous

variable [T2Space X]

theorem comparison_symm_continuous (h : ∀ i,AcyclicOne (D.patch i)) :
    let _ := Families.natural (D.whole : Set X)
    Continuous (D.comparisonIso h).symm := by
  let _ := Families.natural (D.whole : Set X)
  let _ := D.cohom_convex
  let q := (D.comparisonIso h).symm
  apply (Families.continuous_iff (id : Panels (D.whole : Set X) → _) q.toLinearMap).mpr
  intro F
  apply F.descend_open D.opened D.patch_le (D.opened.surjective_open D.patch_le h) q
  change Continuous (fun x : D.cycles => q (D.comparison (D.toCohom x)))
  have eq : (fun x : D.cycles => q (D.comparison (D.toCohom x))) = (D.toCohom : D.cycles → D.Cohom) :=
    funext fun x => (D.comparisonIso h).symm_apply_apply (D.toCohom x)
  rw [eq]
  exact D.boundaries.continuous_mkQ

def stageHomeo (h : ∀ i,AcyclicOne (D.patch i)) :
    let _ := Families.natural (D.whole : Set X)
    D.Cohom ≃L[ℂ] (convergent (D.whole : Set X)).HOne := by
  let _ := Families.natural (D.whole : Set X)
  exact { D.comparisonIso h with
    continuous_toFun := D.comparison_continuous
    continuous_invFun := D.comparison_symm_continuous h }

end Panels

end
end ANNS.ChapterIV.JetTopology
