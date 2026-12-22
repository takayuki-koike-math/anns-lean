module

public import ANNS.ChapterIII.CartanLocalBoundary

public import ANNS.ChapterIII.BoundaryNormal

/-! # ANNS §2.10. Quadratic contact forces a strictly negative Levi direction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

open ANNS.OneVariable MeasureTheory

theorem Contact.negative_gap (b : Contact Ω z F) (a : Side Ω ρ (F z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 z, ρ (F y) ≤ -ε * ‖y-z‖^2 := by
  obtain ⟨u,h⟩ := a.outward
  obtain ⟨c,t,j⟩ := b.gap
  let d := c / (‖u‖+1)
  have k : 0 < d := by unfold d; positivity
  have l : d * ‖u‖ < c := by
    have m : d * (‖u‖+1) = c := div_mul_cancel₀ _ (by positivity)
    linarith
  let r := fun y : ℂ => d * ‖y-z‖^2
  have m : Tendsto r (𝓝 z) (𝓝 0) := by
    have hr : Continuous r := by unfold r; fun_prop
    simpa [r] using hr.tendsto z
  have p := b.analytic.continuousAt.tendsto.prodMk_nhds m
  have e : Tendsto (fun y => F y + r y • u) (𝓝 z) (𝓝 (F z)) := by
    simpa using b.analytic.continuousAt.tendsto.add (m.smul_const u)
  refine ⟨d/2,half_pos k,?_⟩
  filter_upwards [p.eventually (a.normal_growth h),e.eventually a.sign,j] with y hy i q
  by_cases hz : y = z
  · simp [hz,a.defines.zero]
  have v := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have n : F y + r y • u ∈ Ω := by
    apply q
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < r y from mul_pos k v)]
    unfold r
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right l v
  have b' : r y / 2 ≤ ρ (F y + r y • u) - ρ (F y) := hy (mul_pos k v).le
  have b'' := i.mp n
  unfold r at b'
  linarith

theorem laplacian_negative {f : ℂ → ℝ} (s : ContDiffAt ℝ 2 f z) (d : f z = 0)
    (e : 0 < ε) (q : ∀ᶠ y in 𝓝 z, f y ≤ -ε * ‖y-z‖^2) : Δ f z < 0 := by
  obtain ⟨r,⟨t,j⟩,i,l⟩ := ((small_discs q).and (Plane.approximation s (half_pos e))).exists
  have b : circleAverage f z r ≤ -ε * r^2 := by
    have h := circleAverage_mono i (circleIntegrable_const (-ε * r^2) z r) (by
      rw [abs_of_pos t]
      intro y hy
      exact (show f y ≤ -ε * ‖y-z‖^2 from j (sphere_subset_closedBall hy)).trans_eq
        (by rw [mem_sphere_iff_norm.mp hy]))
    rwa [circleAverage_const] at h
  rw [d] at l
  by_contra! m
  linarith [(abs_le.mp l).1,mul_pos e (sq_pos_of_pos t),mul_nonneg (sq_nonneg r) m]

theorem Contact.not_semipositive (b : Contact Ω z F) (a : Side Ω ρ (F z)) :
    ¬Semipositive ρ (F z) := by
  intro k
  obtain ⟨ε,e,q⟩ := b.negative_gap a
  have m : IsLocalMax (ρ ∘ F) z := by
    filter_upwards [q] with y hy
    exact hy.trans ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e.le)
      (sq_nonneg _)).trans_eq a.defines.zero.symm)
  have n := laplacian_negative (a.smooth.comp z b.analytic.harmonicAt.1) a.defines.zero e q
  exact n.not_ge (k.laplacian a.smooth b.analytic m)

theorem LeviPseudoconvex.no_contact (h : LeviPseudoconvex Ω) : NoContact Ω := by
  intro z F b
  obtain ⟨ρ,a,p⟩ := h _ b.at_frontier
  exact b.not_semipositive a p

theorem LeviPseudoconvex.convex (h : LeviPseudoconvex Ω) : DomainConvex Ω :=
  domain_iff_no_contact.mpr h.no_contact

end ANNS.ChapterIII.Cartan.Boundary
