module

public import ANNS.ChapterIII.PerezCoordinateDisc

/-! # ANNS III.3.26. Propagation along an irrational rotation -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {e : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ} {r θ : ℝ} {μ : ℂ}

/-- A closed set that is invariant along a coordinate circle and meets
it contains the circle, by density on the additive quotient. -/
theorem full_rim (he : closedBall (0 : ℂ) r ⊆ e.source) (hr : 0 < r)
    (hk : IsClosed K) (hi : Irrational θ)
    (hm : μ = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))
    (hinv : ∀ z : ℂ, ‖z‖ = r → (e z ∈ K ↔ e (μ * z) ∈ K))
    {z : ℂ} (hz : ‖z‖ = r) (hzK : e z ∈ K) :
    ∀ w : ℂ, ‖w‖ = r → e w ∈ K := by
  let a := (θ : AddCircle (1 : ℝ))
  let u := fun t : AddCircle (1 : ℝ) => (t.toCircle : ℂ) * z
  have hu (t) : ‖u t‖ = r := by simp [u, hz]
  have hstep (t) : e (u t) ∈ K ↔ e (u (a+t)) ∈ K := by
    have heq : u (a+t) = μ * u t := by
      simp only [u, a, AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk,
        div_one, Circle.coe_exp, hm, mul_assoc]
    rw [heq]
    exact hinv _ (hu t)
  have hall (i : ℤ) : e (u (i • a)) ∈ K := by
    induction i using Int.induction_on with
    | zero => simpa [u] using hzK
    | succ n ih =>
      rw [add_smul, one_smul, add_comm]
      exact (hstep _).mp ih
    | pred n ih =>
      apply (hstep _).mpr
      rw [sub_smul, one_smul, add_sub_cancel]
      exact ih
  have hd : DenseRange (fun k : ℤ => k • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hi)
  have hv : Continuous u := by unfold u; fun_prop
  have ht (t) : e (u t) ∈ K := by
    have hs : u t ∈ e.source := he (by rw [mem_closedBall, dist_zero_right, hu])
    change (e ∘ u) t ∈ K
    refine closure_minimal ?_ hk
      (mem_closure_image ((e.continuousAt hs).comp (hv.continuousAt (x := t))) (hd t))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hall i
  intro w hw
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
  let v : Circle := ⟨w/z, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_div, hw, hz, div_self hr.ne'])⟩
  obtain ⟨t,h⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective v
  rw [AddCircle.homeomorphCircle_apply] at h
  have eq : u t = w := by
    rw [show u t = (t.toCircle : ℂ) * z from rfl, h]
    exact div_mul_cancel₀ _ hn
  exact eq ▸ ht t

/-- The topological half of III.3.26. Only a local coordinate and geometric
invariance are needed, with no regularity assumed on the continuum. -/
theorem interior_of_invariant_rotation (he : (0 : ℂ) ∈ e.source) (hz : e 0 = 0)
    (hk : IsCompact K) (hc : IsPreconnected K) (hfull : IsPreconnected Kᶜ)
    (h0 : (0 : ℂ) ∈ K) (hn : K.Nontrivial) (hi : Irrational θ)
    (hm : μ = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))
    (hinv : ∀ᶠ z in 𝓝 0, e z ∈ K ↔ e (μ * z) ∈ K) :
    (0 : ℂ) ∈ interior K := by
  obtain ⟨r, hr, hs, hv, hout⟩ := small_disc he hz hn hinv
  have ho := e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hs)
  have hmem : (0 : ℂ) ∈ e '' ball (0 : ℂ) r := ⟨0, mem_ball_self hr, hz⟩
  obtain ⟨z, hzr, hzk⟩ := hit_rim hs hc ⟨0, h0, hmem⟩ hout
  have hm' := full_rim hs hr hk.isClosed hi hm
    (fun x hx => hv x (by rw [mem_closedBall,dist_zero_right,hx])) hzr hzk
  exact interior_maximal (fill_rim hs hk hfull hm') ho hmem

end ANNS.ChapterIII.Dynamics.Perez
