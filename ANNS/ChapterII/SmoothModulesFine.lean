module

public import ANNS.ChapterII.ContinuousModulesFine
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Instances.Real

/-! # ANNS II.3.64. Modules over smooth complex-valued functions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

namespace FunctionRegularity
open SheafModules
open scoped ContDiff Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : TopCat.{u}) [ChartedSpace H X]

def smoothFunctions : FunctionRegularity X where
  good f x := ContMDiffAt I 𝓘(ℝ,ℂ) ∞ f x
  zero _ := contMDiffAt_const
  one _ := contMDiffAt_const
  add h k := h.add k
  mul {_ _ x} h k := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x h).clm_apply k
  neg h := h.neg

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

theorem smooth_partitions : (smoothFunctions I X).Partitions := by
  intro ι U ho hc
  obtain ⟨f,hs⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho hc
  exact ⟨fun i ↦ f i,fun i x ↦ (Complex.ofRealCLM.contMDiff.comp
    (f i).contMDiff).contMDiffAt (x := x), f.locallyFinite.closure,hs,
    fun x ↦ f.sum_eq_one (Set.mem_univ x)⟩

theorem example_3_64_smooth (F : SheafOfModules.{u} (smoothFunctions I X).sheaf) :
    IsFine _ F ∧ IsSoft _ F ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X _ ⊤ q).obj F) := by
  have hf := fine_of_partitions _ (smooth_partitions I X) F
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  exact ⟨hf,proposition_3_63_iii _ F hf⟩

end FunctionRegularity

end ANNS.ChapterII
