module

public import ANNS.ChapterIII.KazamaEquation

/-! # ANNS III.2.198. The range is the closed hyperplane of zero Laurent average under (233) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
open ANNS.AnnularCauchy
variable {f : ℂ → ℂ} {C r R s : ℝ}

theorem rotation_solution (hu : ‖u‖ = 1) (d : Bound u) (f : Space starPlane) :
    ∃ b : ℂ → ℂ,OnPunctured b ∧ ∀ z : ℂ,z ≠ 0 → b (u*z) - b z = raw f z - mean f := by
  obtain ⟨g,h,a,t,v,w,e⟩ := parts f
  obtain ⟨i,j⟩ := entire_solution d hu a
  obtain ⟨k,l⟩ := entire_solution (inverse_bound hu d) (by rw [norm_inv,hu,inv_one]) t
  refine ⟨fun z => solution u g z + solution u⁻¹ h z⁻¹,?_,?_⟩
  · exact fun z hz => (i z).add ((k _).comp (analyticAt_id.inv hz))
  intro z hz
  dsimp only
  rw [e z hz,mul_inv,add_sub_add_comm,j,l,v,w,sub_zero]
  change g z - term f + h z⁻¹ = g z + h z⁻¹ - term f
  ring

theorem range_remainder (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u)
    (f : Space starPlane) : f - constants (mean f) ∈ (operator p).range := by
  obtain ⟨b,hb,e⟩ := rotation_solution hu d f
  refine ⟨make (U:=starPlane) (f:=b) hb,values_ext fun z => ?_⟩
  change b (u*z.val) - b z.val = values starPlane f z - values starPlane (constants (mean f)) z
  rw [e z.val z.property,constant_value,raw,extend_eq _ z.property]

theorem range_le (p : stable u starPlane) :
    (operator p).range ≤ LinearMap.ker mean.toLinearMap := by
  rintro _ ⟨f,rfl⟩
  exact mean_diff p f

theorem range_eq (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) :
    (operator p).range = LinearMap.ker mean.toLinearMap := by
  refine le_antisymm (range_le p) ?_
  intro f hf
  change mean f = 0 at hf
  simpa only [hf,map_zero,sub_zero] using range_remainder p hu d f

theorem closed (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) :
    IsClosed ((operator p).range : Set (Space starPlane)) := by
  rw [range_eq p hu d]
  exact mean.isClosed_ker

def reduce (p : stable u starPlane) : Coker p →L[ℂ] ℂ where
  toLinearMap := (operator p).range.liftQ mean.toLinearMap (range_le p)
  cont := (operator p).range.isQuotientMap_mkQ.continuous_iff.mpr mean.continuous

def insert (p : stable u starPlane) : ℂ →L[ℂ] Coker p where
  toLinearMap := (operator p).range.mkQ.comp constants.toLinearMap
  cont := (operator p).range.continuous_mkQ.comp constants.continuous

theorem reduce_mk (p : stable u starPlane) (f : Space starPlane) :
    reduce p ((operator p).range.mkQ f) = mean f := rfl

theorem reduce_insert (p : stable u starPlane) (c : ℂ) :
    reduce p (insert p c) = c := mean_constant _

theorem insert_reduce (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) (q : Coker p) :
    insert p (reduce p q) = q := by
  refine Submodule.Quotient.induction_on (operator p).range q fun f => ?_
  change (operator p).range.mkQ (constants (mean f)) = (operator p).range.mkQ f
  rw [eq_comm,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (range_remainder p hu d f)

def quotient (p : stable u starPlane) (hu : ‖u‖ = 1) (d : Bound u) :
    Coker p ≃L[ℂ] ℂ :=
  { (reduce p).toLinearMap with
    invFun := insert p
    left_inv := insert_reduce p hu d
    right_inv := reduce_insert p
    continuous_toFun := (reduce p).continuous
    continuous_invFun := (insert p).continuous }

theorem closed_iff (p : stable u starPlane) (hu : ‖u‖ = 1) (k : Nonresonant u) :
    IsClosed ((operator p).range : Set (Space starPlane)) ↔ Bound u :=
  ⟨fun h => Classical.byContradiction fun e => not_closed p hu k e h,closed p hu⟩

end ANNS.ChapterIII.Kazama

