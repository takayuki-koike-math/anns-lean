module

public import ANNSUedaBridge.WeldingSmooth

/-! # ANNS III.3.11. Oriented smooth circle diffeomorphisms. -/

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

/-- A pair of mutually inverse smooth traces, with positive angular derivatives. -/
structure Diffeo (k l : ℂ → ℂ) : Prop where
  maps : MapsTo k rim rim
  back : MapsTo l rim rim
  left : LeftInvOn l k rim
  right : RightInvOn l k rim
  smooth : Smooth k
  inverse : Smooth l
  pos : Positive k
  rev : Positive l

theorem Diffeo.symm (p : Diffeo k l) : Diffeo l k :=
  ⟨p.back,p.maps,p.right,p.left,p.inverse,p.smooth,p.rev,p.pos⟩

theorem Diffeo.surj (p : Diffeo k l) : SurjOn k rim rim :=
  fun y hy => ⟨l y,p.back hy,p.right hy⟩

theorem Diffeo.bij (p : Diffeo k l) : BijOn k rim rim :=
  ⟨p.maps,p.left.injOn,p.surj⟩

theorem Diffeo.comp (p : Diffeo k l) (q : Diffeo m n) :
    Diffeo (k ∘ m) (n ∘ l) :=
  ⟨p.maps.comp q.maps,q.back.comp p.back,
    fun x hx => by rw [comp_apply,comp_apply,p.left (q.maps hx),q.left hx],
    fun x hx => by rw [comp_apply,comp_apply,q.right (p.back hx),p.right hx],
    p.smooth.comp q.smooth q.maps,q.inverse.comp p.inverse p.back,
    p.pos.comp q.pos q.maps,q.rev.comp p.rev p.back⟩

theorem rotation_diffeo (h : μ ∈ rim) : Diffeo (rotBy μ) (rotBy μ⁻¹) :=
  ⟨rotation_maps h,rotation_maps (rotBy_inv h),
    fun _ _ => inv_mul_cancel_left₀ (unit_ne h) _,
    fun _ _ => mul_inv_cancel_left₀ (unit_ne h) _,
    (rotation_analytic _).smooth,(rotation_analytic _).smooth,
    rotation_positive _,rotation_positive _⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
