module

public import ANNS.ChapterIII.PerezContactCollar
public import ANNS.ChapterIII.CircleInvariantCurve

/-! # ANNS III.3.24. Uniform bounds on an exterior annulus. -/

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

open Collar

/-- Approach from outside, uniformly over the angle. -/
def outside := Filter.comap (fun z : ℂ => ‖z‖) (𝓝[>] (1:ℝ))

variable {P : ℂ → Prop} {g : Circle ≃ₜ Circle} {hg : PreservesUnitOrientation g}

theorem extract (u : ∀ᶠ z in outside, P z) :
    ∃ r : ℝ, 1 < r ∧ ∀ z ∈ ringSet r, P z := by
  obtain ⟨S,hS,b⟩ := u
  obtain ⟨r,hr,t⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  exact ⟨r,hr,fun _ hz => b (t hz)⟩

theorem radial (v : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), ∀ x : Circle, P ((s:ℂ)*x)) :
    ∀ᶠ z in outside, P z := by
  refine ⟨_,v,?_⟩
  intro z hz
  have h : P ((‖z‖:ℂ)*Circle.exp z.arg) := hz _
  rwa [Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I] at h

theorem around (v : ∀ x : Circle, ∀ᶠ z in 𝓝 (x:ℂ), P z) :
    ∀ᶠ z in outside, P z :=
  radial ((uniform_circle v).filter_mono nhdsWithin_le_nhds)

theorem ring_eventually (v : 1 < r) : ∀ᶠ z in outside, z ∈ ringSet r :=
  ⟨Ioo 1 r,Ioo_mem_nhdsGT v,fun _ hz => hz⟩

theorem upper (e : Extends g H) (v : 1 < r) :
    ∀ᶠ z in outside, ‖H z‖ < r := by
  apply around
  intro x
  apply (e.hol x).continuousAt.norm.eventually_lt continuousAt_const
  rwa [e.agrees,Circle.norm_coe]

theorem maps_ring (a : RealAnalytic g hg) (e : Extends g H) (v : 1 < r) :
    ∀ᶠ z in outside, H z ∈ ringSet r :=
  (radial (P := fun z => 1 < ‖H z‖) (exterior a e)).and (upper e v)

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
