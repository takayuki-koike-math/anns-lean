module

public import ANNS.ChapterIII.HardyFunction

/-! # ANNS III.1.24. The interior determines extendible functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} {U : Set E} {r ρ : ℝ} {f g : E × W ι → ℂ}

open UniformSpace
variable [Nonempty ι] [CompactSpace ↥K] {hr : 0 < r}

omit [Nonempty ι] [CompactSpace ↥K] in
theorem ofAnalytic_ext (hr : 0 < r) (hf : RegularOn K r f) (hg : RegularOn K r g)
    (he : EqOn f g (K ×ˢ ball 0 r)) : ofAnalytic hr hf = ofAnalytic hr hg := by
  have hi : K ×ˢ closedBall (0 : W ι) r ⊆ closure (K ×ˢ ball 0 r) := by
    rw [closure_prod_eq,closure_ball 0 hr.ne']
    exact Set.prod_mono subset_closure (Subset.refl _)
  have h := he.of_subset_closure hf.continuousOn hg.continuousOn
    (Set.prod_mono (Subset.refl K) ball_subset_closedBall) hi
  apply Subtype.ext
  ext x : 1
  have eq : boundary hr.le (slice_regular hf x.property) =
      boundary hr.le (slice_regular hg x.property) :=
    ContinuousMap.ext (fun t ↦ h (x := (x.val,r • t.val)) ⟨x.property,sphere_mem hr.le t⟩)
  exact congrArg (traceL r) eq

theorem ev_ext {a b : A K ι hr}
    (h : ∀ p ∈ K ×ˢ ball 0 r, ev K ι hr p a = ev K ι hr p b) : a = b := by
  rw [← ofAnalytic_representative a,← ofAnalytic_representative b]
  apply ofAnalytic_ext
  intro p hp
  simpa only [ev_eq _ hp] using h p hp

theorem function_eval_continuous (p : E × W ι) :
    Continuous (fun x : X K ι hr ↦ function x p) :=
  (extendFunctional (ev K ι hr p)).continuous

theorem function_add (x y : X K ι hr) (p : E × W ι) :
    function (x+y) p = function x p + function y p := map_add (extendFunctional _) x y

theorem function_smul (c : ℂ) (x : X K ι hr) (p : E × W ι) :
    function (c • x) p = c • function x p := map_smul (extendFunctional _) c x

end ANNS.ChapterIII.Hardy
