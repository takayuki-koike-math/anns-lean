module

public import ANNS.ChapterIII.TangentIndexCircle

/-! # ANNS v1.2 p.517, III.2.178. Conjugating a zero reverses its local index -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 720000

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical Real ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.TangentIndex


variable {F g : ℂ → ℂ} {a : ℂ} {m : ℕ}

theorem direction_small (a : ℂ) {r : ℝ} (hr : 0 < r) (t : I) :
    direction (around a r t - a) = circleCover t := by
  rw [around,add_sub_cancel_left,direction_scale hr,direction_unit]

theorem factor_on_circle {r : ℝ} (hr : 0 < r) (ha : g a ≠ 0)
    (hd : ∀ t, ContinuousAt g (around a r t) ∧ g (around a r t) ≠ 0 ∧
      g (around a r t) / g a ∈ Complex.slitPlane ∧
      F (around a r t) = conj (around a r t - a) ^ m * g (around a r t)) :
    OnCircle F a r (-(m:ℤ)) := by
  let p (t : I) := (g (around a r t) / g a).arg
  have hc : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (hd t).2.2.1).comp (f:=fun s ↦ g (around a r s) / g a)
      (((hd t).1.comp (around_continuous a r).continuousAt).div_const (g a))
  have hne (t : I) : conj (around a r t - a) ≠ 0 := by
    exact fun h ↦ sub_ne_zero.mpr (around_ne a hr t)
      ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  refine of_angle m (direction (g a)) p hc (by simp only [p,around_one]) ?_ ?_
  · intro t
    rw [(hd t).2.2.2]
    exact mul_ne_zero (pow_ne_zero m (hne t)) (hd t).2.1
  intro t
  rw [(hd t).2.2.2,direction_mul (pow_ne_zero m (hne t)) (hd t).2.1,
    direction_pow (hne t),direction_conj (sub_ne_zero.mpr (around_ne a hr t)),
    direction_small a hr,argument_factor (hd t).2.1 ha]

/-- The factor multiplying the conjugated power only needs to be continuous
and nonzero at the center, with continuity on a neighborhood. -/
theorem of_conjugate_factor (hg : ∀ᶠ z in 𝓝 a, ContinuousAt g z) (ha : g a ≠ 0)
    (hf : ∀ᶠ z in 𝓝 a, F z = conj (z - a) ^ m * g z) :
    HasIndex F a (-(m:ℤ)) := by
  have h₀ : g a / g a ∈ Complex.slitPlane := by
    rw [div_self ha]
    exact Complex.one_mem_slitPlane
  have hb := (hg.self_of_nhds.div_const (g a)).eventually
    (Complex.isOpen_slitPlane.eventually_mem h₀)
  have hc := around_eventually
    (hg.and ((hg.self_of_nhds.eventually_ne ha).and (hb.and hf)))
  filter_upwards [self_mem_nhdsWithin,hc] with r hr hd
  exact factor_on_circle hr ha hd

end ANNS.ChapterIII.ComplexGeometry.TangentIndex
