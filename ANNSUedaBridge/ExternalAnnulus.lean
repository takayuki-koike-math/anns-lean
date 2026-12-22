module

public import ANNSUedaBridge.ExternalTrace
public import ANNS.ChapterIII.PerezExteriorComposition
public import ANNSUedaBridge.TransferStability

/-! # ANNS III.3.11. Local and uniform control near the exterior side of the unit circle. -/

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
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

/-- Eventually every exterior point lies in the indicated radial family. -/
theorem outside_param {P : ℂ → Prop}
    (p : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ z : Circle, P ((s:ℂ)*z)) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → P z := by
  obtain ⟨r,hr,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p
  refine ⟨r,hr,?_⟩
  intro z a b
  have q : 0 < ‖z‖ := zero_lt_one.trans a
  let w : Circle := ⟨z/‖z‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos q,div_self q.ne']⟩
  have v : (‖z‖:ℂ)*w = z := mul_div_cancel₀ z (ofReal_ne_zero.mpr q.ne')
  exact v ▸ (show P ((‖z‖:ℂ)*w) from u ⟨a,b⟩ w)

theorem outside_local {P : ℂ → Prop}
    (p : ∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), P w) :
    ∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → P z :=
  outside_param (eventually_nhdsWithin_of_eventually_nhds (Collar.uniform_circle p))

theorem outside_range (a : PreservesUnitOrientation k) (b : Collar.Extends k H)
    (c : Collar.Extends k.symm J) (p : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s →
      1 < ‖H z‖ ∧ ‖H z‖ < r := by
  have u : ∀ᶠ t : ℝ in 𝓝 1, ∀ z : Circle, ‖H ((t:ℂ)*z)‖ < r := by
    apply Collar.uniform_circle (P := fun z => ‖H z‖ < r)
    intro z
    exact (b.hol z).continuousAt.norm.eventually (gt_mem_nhds (by change ‖H (z:ℂ)‖ < r; rwa [b.agrees,Circle.norm_coe]))
  apply outside_param
  filter_upwards [Collar.exterior (Collar.analytic_of_extensions b c a) b,
    eventually_nhdsWithin_of_eventually_nhds u] with t l v z
  exact ⟨l z,v z⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
