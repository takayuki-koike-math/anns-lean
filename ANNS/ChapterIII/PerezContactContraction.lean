module

public import ANNS.ChapterIII.PerezContactContinuity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-! # ANNS III.3.24. Shrinking the parameter collar into an arbitrarily small neighborhood. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open ContinuousMap

def level (R r : ℝ) (t : unitInterval) : ℝ := (1-(t:ℝ))*R + t*r

theorem level_pos (b : 1 < R) (c : 1 < r) (t : unitInterval) : 1 < level R r t := by
  unfold level
  rcases t.property with ⟨j,k⟩
  have h := mul_le_mul_of_nonneg_left b.le (sub_nonneg.mpr k)
  by_cases e : (t:ℝ) = 0
  · simpa [e] using b
  have u := mul_lt_mul_of_pos_left c (lt_of_le_of_ne j (Ne.symm e))
  linarith

theorem motion_cont (a : Param K h R) (k : IsClosed K) (c : 1 < r) :
    Continuous (fun y : unitInterval × domain K h R =>
      trim K h (level R r y.1) y.2) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have w : Continuous (fun y : unitInterval × domain K h R => level R r y.1) := by
    unfold level
    fun_prop
  exact trim_cont a k (continuous_subtypeVal.comp continuous_snd).continuousAt
    w.continuousAt (level_pos a.radius c y.1) y.2.property

/-- It is sufficient to have a continuous map of the whole plane back into
the domain which fixes one thinner collar pointwise. -/
theorem contractible_of_fixed (a : Param K h R) (k : IsClosed K) (l : 1 < s)
    (F : C(ℂ,domain K h R)) (fix : ∀ x ∈ domain K h s, (F x:ℂ) = x) :
    ContractibleSpace (domain K h R) := by
  obtain ⟨r,br,rs⟩ := exists_between l
  let i : C(domain K h R,ℂ) := ⟨fun x => trim K h r x,
    continuous_iff_continuousAt.mpr (fun x => trim_cont a k
      continuous_subtypeVal.continuousAt continuousAt_const br x.property)⟩
  have u : (ContinuousMap.id (domain K h R)).Homotopic (F.comp i) := by
    refine ⟨⟨⟨fun y => ⟨trim K h (level R r y.1) y.2,
      trim_self a (level_pos a.radius br y.1) y.2.property⟩,
      (motion_cont a k br).subtype_mk _⟩,fun x => ?_,fun x => ?_⟩⟩
    · apply Subtype.ext
      change trim K h (level R r 0) x = x
      rw [show level R r 0 = R by simp [level]]
      exact trim_id a le_rfl le_rfl x.property
    apply Subtype.ext
    change trim K h (level R r 1) x = (F (trim K h r x):ℂ)
    rw [show level R r 1 = r by simp [level]]
    exact (fix _ (trim_into a br rs x.property)).symm
  have n : (F.comp i).Nullhomotopic :=
    ((id_nullhomotopic ℂ).comp_right F).comp_left i
  obtain ⟨z,b⟩ := n
  exact (contractible_iff_id_nullhomotopic (domain K h R)).mpr ⟨z,u.trans b⟩

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
