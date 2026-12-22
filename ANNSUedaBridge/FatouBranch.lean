module

public import ANNSUedaBridge.FatouInfinity

/-! # ANNS III.3.16. A holomorphic inverse branch and its image domain. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

/-- A holomorphic inverse branch of the approximate coordinate over a half-plane. -/
structure Chart (R : ℝ) (φ Z : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ φ (Half R)
  inverse : ∀ z ∈ Half R, AnalyticAt ℂ Z (φ z)
  left : ∀ z ∈ Half R, Z (φ z) = z
  nonzero : ∀ z ∈ Half R, φ z ≠ 0
  tends : Tendsto φ right (𝓝 0)

namespace Chart
variable (C : Chart R φ Z)
include C

theorem inj : InjOn φ (Half R) := (show LeftInvOn Z φ (Half R) from C.left).injOn

theorem inverse_inj : InjOn Z (φ '' Half R) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
  rw [C.left x hx,C.left y hy] at e
  rw [e]

theorem derivative (hz : z ∈ Half R) : deriv φ z ≠ 0 := by
  have v : Z ∘ φ =ᶠ[𝓝 z] id := (half_open R).eventually_mem hz |>.mono C.left
  have u := v.deriv_eq
  rw [deriv_comp _ (C.inverse z hz).differentiableAt (C.hol z hz).differentiableAt,
    deriv_id] at u
  exact right_ne_zero_of_mul (u.trans_ne one_ne_zero)

theorem opened : IsOpen (φ '' Half R) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← (C.hol z hz).hasStrictDerivAt.map_nhds_eq (C.derivative hz)]
  exact mem_map.mpr (mem_of_superset ((half_open R).mem_nhds hz)
    (Set.subset_preimage_image _ _))

theorem connected : IsConnected (φ '' Half R) :=
  ((half_convex R).isConnected (half_nonempty R)).image φ C.hol.continuousOn

theorem boundary : (0:ℂ) ∈ frontier (φ '' Half R) := by
  refine ⟨mem_closure_of_tendsto (C.tends.comp real_right) ?_,?_⟩
  · exact (real_right.eventually (half_right R)).mono fun x hx => ⟨_,hx,rfl⟩
  intro h
  obtain ⟨w,hw,he⟩ := interior_subset h
  exact C.nonzero w hw he

end Chart
end Fatou
end
end ANNS.ChapterIII.Dynamics
