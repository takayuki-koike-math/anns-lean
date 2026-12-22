module

public import ANNS.ChapterIII.PerezSupportCircle
public import ANNS.ChapterIII.PerezSupportMaximum

/-! # ANNS III.3.29. Full support of exterior harmonic measure

If the boundary values avoid a ball almost everywhere, test the map against
a bounded holomorphic function with a cancelled simple zero. The Poisson
estimate applied to this test contradicts the exterior collar estimates.
-/

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Real

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
  {ν : Measure Circle} {p : Circle → frontier K}

namespace Gap

theorem test_ring {u : ℂ} (h : OpenPartialHomeomorph ℂ ℂ) (i : ℕ) (θ : ℝ) :
    test h u (circleMap 0 (ringRadius i) θ) = outside h u (radial (Circle.exp (-θ)) i) := by
  have hn : circleMap 0 (ringRadius i) θ ≠ 0 := by
    rw [← norm_pos_iff,norm_circleMap_zero,abs_of_pos (ring_pos i)]
    exact ring_pos i
  rw [test_eq h u hn,circleMap_zero,mul_inv,ringRadius,Complex.ofReal_inv,inv_inv,radial,
    Circle.exp_neg,Circle.coe_inv,Circle.coe_exp]

theorem bound_of_missing_ball (hp : Rays.ProjectsLength ν)
    (hh : ExteriorHolomorphic K h) (hb : BoundaryValues h ν p)
    {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hmiss : ∀ᵐ y ∂ν, 2*δ ≤ dist x (p y).val)
    (u v : ℂ) (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) (hne : u ≠ v) (hux : dist x (h u) < δ) :
    δ * ‖v-u‖ ≤ ‖factor u v‖ * ‖h v - h u‖ := by
  have ha : ∀ᵐ θ ∂volume.restrict (Ioc (-π) π),
      ∀ᶠ i in atTop, ‖test h u (circleMap 0 (ringRadius i) θ)‖ ≤ 1/δ := by
    filter_upwards [reflect_ae hp (hb.and hmiss)] with θ ht
    let y := Circle.exp (-θ)
    have hd : δ < ‖(p y).val - h u‖ := by
      rw [← dist_eq_norm]
      have hm : 2*δ ≤ dist x (p y).val := ht.2
      linarith [dist_triangle x (h u) (p y).val,dist_comm (h u) (p y).val]
    have hrad := radial_bound hh.toExterior hδ hu (ht.1 _ (radial_angular y)) hd
    filter_upwards [hrad] with i hi
    rw [test_ring]
    exact hi
  have hv₀ := zero_lt_one.trans hv
  have hne' := inv_ne_zero (norm_pos_iff.mp hv₀)
  have hm : v⁻¹ ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact inv_lt_one_of_one_lt₀ hv
  obtain ⟨B,hB,hb'⟩ := outside_bounded hh hu
  have htest : ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → ‖test h u z‖ ≤ B := by
    intro z hz hz'
    rw [test_eq _ _ hz']
    exact hb' _ (inv_out hz hz')
  have he := maximum (analytic_test hh hu) hB htest (one_div_pos.mpr hδ) ha hm
  rw [test_eq _ _ hne',inv_inv] at he
  exact (estimate_iff hh.toExterior hδ hu hv hne).mp he

end Gap

/-- Every nonempty relatively open subset of the frontier has positive
exterior harmonic measure. No regularity of the frontier is required. -/
theorem harmonic_full_support (hp : Rays.ProjectsLength ν) (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hb : BoundaryValues h ν p) :
    Measure.IsOpenPosMeasure (harmonicMeasure ν p) := by
  constructor
  intro U hU hn hz
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hδ : 0 < r/2 := by positivity
  have hmiss : ∀ᵐ y ∂ν, 2*(r/2) ≤ dist x.val (p y).val := by
    rw [harmonic_apply hh.toExterior hb hU.measurableSet] at hz
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro y hy
    apply hsub
    rw [mem_ball,dist_comm]
    change dist x.val (p y).val < r
    exact (not_le.mp hy).trans_eq (by ring)
  exact no_uniform_gap hh.toExterior hk x.property hδ
    (Gap.bound_of_missing_ball hp hh hb hδ hmiss)

end ANNS.ChapterIII.Dynamics.Perez
