module

public import Oka.NormalizeCuspCutMap
public import Oka.AnalyticSpaceImageDominant

/-! A finite surjective epimorphism whose pullback to a dual-number point is surjective but not an epimorphism. -/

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

theorem eps_square : epsilon ^ 2 = 0 := by
  apply centerEquiv.injective
  rw [map_pow,epsilon,RingEquiv.apply_symm_apply,map_zero,sq]
  refine TrivSqZeroExt.ext (zero_mul _) ?_
  change (0 : ℂ) * 1 + 1 * 0 = 0
  rw [zero_mul,mul_zero,zero_add]

theorem image_ideal : ProperImage.equations projection center = Ideal.span {epsilon} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr ?_))
  · intro x h
    rw [Ideal.mem_span_singleton]
    refine ⟨centerEquiv.symm ((centerEquiv x).snd,0),centerEquiv.injective ?_⟩
    rw [map_mul,epsilon,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
    refine TrivSqZeroExt.ext (((image_iff x).mp h).trans (zero_mul _).symm) ?_
    change (centerEquiv x).snd = (0 : ℂ) * 0 + 1 * (centerEquiv x).snd
    rw [zero_mul,one_mul,zero_add]
  rw [← projection_ker]
  exact killed_epsilon

theorem image_nonzero : ProperImage.equations projection center ≠ ⊥ := by
  intro h
  have t : epsilon ∈ RingHom.ker onDual := killed_epsilon
  rw [projection_ker,h,Submodule.mem_bot] at t
  exact epsilon_ne t

theorem change_fails : ProperImage.equations projection center ≠
    Ideal.map (cut.inclusion.stalkMap center)
      (ProperImage.equations normalizationMap (cut.inclusion.base center)) := by
  have t : ProperImage.equations normalizationMap (cut.inclusion.base center) = ⊥ :=
    normalization_image
  rw [t,Ideal.map_bot]
  exact image_nonzero

theorem comparison_fails :
    ¬ IsIso (ProperImage.comparison cartesian normalization_proper) := by
  rw [ProperImage.comparison_iso_iff,ProperImage.square_iff]
  exact fun e => change_fails (congrArg (fun F : ClosedIdeal cut.space => F.ideal center) e)

theorem nonflat : ¬ BaseChange.FlatAt cut.inclusion center :=
  fun u => change_fails (BaseChange.proper_image_at cartesian normalization_proper center u)

theorem epimorphism : Epi normalizationMap :=
  ProperImage.epi_of_zero _ normalization_proper (Normalization.image_zero recognized.target)

theorem still_onto : Function.Surjective projection.base :=
  BaseChange.surjective_pullback cartesian (Normalization.onto recognized.target)

theorem not_epi : ¬ Epi projection := by
  have := cut_single
  intro t
  exact image_nonzero (ProperImage.zero_point projection center)
end Oka.Grauert.Normalize.Cuspidal
