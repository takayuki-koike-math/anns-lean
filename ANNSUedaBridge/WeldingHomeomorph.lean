module

public import ANNSUedaBridge.WeldingDiffeo

/-! # ANNS III.3.11. Realization by actual circle homeomorphisms. -/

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

open scoped ContDiff
variable {l m n : ℂ → ℂ}

def circleMap (t : MapsTo k rim rim) (z : Circle) : Circle :=
  onCircle (k z) (t (unit_circle z))

@[simp] theorem coe_circleMap (t : MapsTo k rim rim) (z : Circle) :
    (circleMap t z : ℂ) = k z := rfl

theorem continuous_map (t : MapsTo k rim rim) (p : ContinuousOn k rim) :
    Continuous (circleMap t) :=
  (p.comp_continuous (f := fun z : Circle => (z:ℂ))
    continuous_subtypeVal unit_circle).subtype_mk _

def Diffeo.homeo (p : Diffeo k l) : Circle ≃ₜ Circle where
  toFun := circleMap p.maps
  invFun := circleMap p.back
  left_inv z := Subtype.ext (p.left (unit_circle z))
  right_inv z := Subtype.ext (p.right (unit_circle z))
  continuous_toFun := continuous_map p.maps p.smooth.continuousOn
  continuous_invFun := continuous_map p.back p.inverse.continuousOn

@[simp] theorem Diffeo.coe (p : Diffeo k l) (z : Circle) :
    (p.homeo z : ℂ) = k z := rfl

@[simp] theorem Diffeo.coe_symm (p : Diffeo k l) (z : Circle) :
    (p.homeo.symm z : ℂ) = l z := rfl

theorem analytic_iff (t : MapsTo k rim rim) :
    TraceAnalytic k ↔ ∃ G : ℂ → ℂ, (∀ z : Circle, AnalyticAt ℂ G (z:ℂ)) ∧
      (∀ z : Circle, G z = circleMap t z) := by
  constructor
  · rintro ⟨G,v,e⟩
    exact ⟨G,fun z => v _ (unit_circle z),fun z => e (unit_circle z)⟩
  rintro ⟨G,v,e⟩
  exact ⟨G,fun z hz => v (onCircle z hz),fun z hz => e (onCircle z hz)⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
