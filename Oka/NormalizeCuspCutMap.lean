module

public import Oka.NormalizeCuspCutUpstairs

/-! The morphism between the two dual-number points kills the nilpotent direction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Cuspidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Second FiniteMap AnalyticSpace
attribute [local instance] branchLC
local notation "R" => baseStalk target origin
local notation "S" => imageStalk target origin
local notation "ι" => algebraMap R S

abbrev onDual := projection.atPoint upstairs upstairs_base

theorem onDual_pull (r : R) :
    onDual (cut.inclusion.stalkMap center r) = fromImage (ι r) := by
  have p : (pull.inclusion ≫ normalizationMap).base upstairs = origin := branchPoint.property
  have q : (projection ≫ cut.inclusion).base upstairs = origin :=
    (congrArg cut.inclusion.base upstairs_base).trans center_base
  have e := (at_comp projection cut.inclusion upstairs upstairs_base center_base q r).symm.trans
    ((DFunLike.congr_fun (at_equal cartesian.w upstairs p q).symm r).trans
      (at_comp pull.inclusion normalizationMap upstairs rfl branchPoint.property p r))
  refine e.trans ?_
  exact congrArg (pull.inclusion.stalkMap upstairs)
    ((DFunLike.congr_fun (Normalization.at_branch recognized.target branchPoint) r).trans
      (atBranch_scalar recognized.target branchPoint r).symm)

theorem onDual_formula (x : cut.space.LocalRing center) :
    upstairsEquiv (onDual x) = ((centerEquiv x).fst,0) := by
  obtain ⟨r,rfl⟩ := cut.immersion.onto center x
  rw [onDual_pull,upstairs_value,center_value]
  exact transverse.constants r

theorem dual_formula (a b : ℂ) :
    upstairsEquiv (onDual (centerEquiv.symm (a,b))) = (a,0) := by
  rw [onDual_formula,RingEquiv.apply_symm_apply]
  rfl

def epsilon := centerEquiv.symm (0,1)

theorem epsilon_ne : epsilon ≠ 0 := by
  intro t
  have h := congrArg centerEquiv t
  rw [epsilon,RingEquiv.apply_symm_apply,map_zero] at h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg TrivSqZeroExt.snd h)

theorem killed_epsilon : onDual epsilon = 0 := by
  apply upstairsEquiv.injective
  rw [epsilon,dual_formula,map_zero]
  rfl

theorem projection_ker :
    RingHom.ker onDual = ProperImage.equations projection center := by
  ext s
  rw [RingHom.mem_ker,ProperImage.over projection
    (BaseChange.proper cartesian normalization_proper)]
  constructor
  · intro h w e
    have t : w = upstairs := upstairs_single.elim _ _
    subst w
    exact h
  exact fun h => h upstairs upstairs_base

theorem image_iff (s : cut.space.LocalRing center) :
    s ∈ ProperImage.equations projection center ↔ (centerEquiv s).fst = 0 := by
  rw [← projection_ker,RingHom.mem_ker,← upstairsEquiv.injective.eq_iff,
    onDual_formula,map_zero]
  exact ⟨fun t => congrArg TrivSqZeroExt.fst t,fun t => TrivSqZeroExt.ext t rfl⟩
end Oka.Grauert.Normalize.Cuspidal
