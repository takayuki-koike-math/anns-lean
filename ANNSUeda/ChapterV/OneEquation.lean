module

public import ANNSUeda.ChapterV.SurfaceGrowth

/-! # ANNS V.4.6(i). One equation through each point and the normalized formula at exponent 2m. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

/-- Checking just one transverse formula per point suffices. -/
theorem transverse_of_one (ha : 0 ≤ a)
    (h : ∀ p : Z,∃ D : Equation Z p,ComparableAt (𝓝[Zᶜ] p.val) u (power (radial D) a)) :
    Transverse Z a u := by
  intro p D
  obtain ⟨E,hE⟩ := h p
  exact hE.trans (((radial_compare E D).mono nhdsWithin_le_nhds).power (radial_pos D) ha)

theorem transverse_of_bounds (ha : 0 ≤ a)
    (h : ∀ p : Z,∃ (D : Equation Z p) (c C : ℝ),0 < c ∧ 0 < C ∧
      ∀ᶠ x in 𝓝[Zᶜ] p.val,
        c * ‖D.func x‖ ^ (-a) ≤ u x ∧ u x ≤ C * ‖D.func x‖ ^ (-a)) :
    Transverse Z a u := by
  apply transverse_of_one ha
  intro p
  obtain ⟨D,c,C,hc,hC,hh⟩ := h p
  exact ⟨D,ComparableAt.of_bounds hc hC
    (hh.mono fun _ hx => ⟨Real.rpow_nonneg (norm_nonneg _) _,hx⟩)⟩

theorem NormalizedAt.transverse {m : ℕ} (h : NormalizedAt Z m φ) : Transverse Z (2*m) φ := by
  apply transverse_of_bounds (by positivity)
  intro p
  obtain ⟨D,b,hb⟩ := h p
  have ht : Tendsto b (𝓝 p.val) (𝓝 1) := by
    rw [← hb.self_of_nhds.2.2.1 p.property]
    exact hb.self_of_nhds.1.continuousAt
  refine ⟨D,1/2,2,by norm_num,by norm_num,eventually_inf_principal.mpr ?_⟩
  filter_upwards [hb,ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with x hx hl hu hn
  rw [hx.2.2.2 hn,mul_comm _ (b x)]
  exact ⟨mul_le_mul_of_nonneg_right hl.le (Real.rpow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_right hu.le (Real.rpow_nonneg (norm_nonneg _) _)⟩

end
end ANNS.ChapterV
