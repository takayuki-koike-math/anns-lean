module

public import ANNSUedaBridge.WeldingRotations
public import ANNSUedaBridge.SmallCyclesAngles
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # ANNS III.3.11. Dense iterates on the unit circle. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def onCircle (x : ℂ) (hx : x ∈ rim) : Circle :=
  ⟨x,show x ∈ sphere 0 1 from rim_sphere ▸ hx⟩

theorem orbit_dense (h : μ ∈ rim) (v : Aperiodic μ) :
    DenseRange (fun n : ℕ => onCircle μ h ^ n) := by
  let H := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  obtain ⟨a,ha⟩ := H.surjective (onCircle μ h)
  have he : a.toCircle = onCircle μ h := by
    simpa only [H,AddCircle.homeomorphCircle_apply] using ha
  have hg : rot a = μ := by rw [rot,he]; rfl
  have b : DenseRange (fun n : ℤ => n • a) := by
    rw [AddCircle.denseRange_zsmul_iff,addOrderOf_eq_zero_iff,← aperiodic_iff,hg]
    exact v
  apply denseRange_zpow_iff_pow.mp
  have t := H.surjective.denseRange.comp b H.continuous
  simpa only [H,Function.comp_def,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zsmul,he] using t

theorem eq_of_orbit (h : μ ∈ rim) (v : Aperiodic μ)
    (p : ContinuousOn f rim) (q : ContinuousOn g rim) (e : ∀ n : ℕ, f (μ^n) = g (μ^n)) :
    EqOn f g rim := by
  have a := p.comp_continuous (continuous_subtypeVal (p := fun z : ℂ => z ∈ sphere 0 1))
    (fun z => unit_circle z)
  have b := q.comp_continuous (continuous_subtypeVal (p := fun z : ℂ => z ∈ sphere 0 1))
    (fun z => unit_circle z)
  have m := (orbit_dense h v).equalizer a b (by
    funext i
    change f (((onCircle μ h)^i:Circle):ℂ) = g (((onCircle μ h)^i:Circle):ℂ)
    rw [Circle.coe_pow]
    exact e i)
  exact fun z hz => congrFun m (onCircle z hz)

end Welding
end
end ANNS.ChapterIII.Dynamics
