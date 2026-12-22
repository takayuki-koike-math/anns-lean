module

public import ANNS.ChapterIII.PerezHausdorff
public import ANNS.ChapterIII.PerezCompactum
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS III.3.24, (265). Exhaustion of a bounded disc image from the inside -/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Hausdorff convergence requires no continuity at the outer boundary.
Compactness lets us choose finitely many centers in the dense subset. -/
theorem hausdorff_of_eventually_mem {X : Type*} [MetricSpace X] {S : Set X}
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hL : (L : Set X) = closure S) (hs : ∀ n, (K n : Set X) ⊆ S)
    (he : ∀ y ∈ S, ∀ᶠ n in atTop, y ∈ K n) :
    Tendsto K atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 2 := half_pos hε
  let U (y : S) := ball (y : X) (ε / 2)
  have hcov : (L : Set X) ⊆ ⋃ y : S, U y := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hL ▸ hx) (ε / 2) hp
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hxy⟩
  obtain ⟨t,ht⟩ := L.isCompact.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  have hw : ∀ᶠ n in atTop, ∀ y ∈ (t : Set S), (y : X) ∈ K n :=
    (eventually_all_finite t.finite_toSet).mpr fun y _ => he y y.property
  filter_upwards [hw] with n hn
  change hausdorffDist (K n : Set X) (L : Set X) < ε
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist hp.le ?_ ?_) (half_lt_self hε)
  · intro x hx
    refine ⟨x,?_,by simpa using hp.le⟩
    rw [hL]
    exact subset_closure (hs n hx)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨y,hn y hy,(mem_ball.mp hxy).le⟩

variable {φ : ℂ → ℂ} {R M : ℝ}

/-- The radii can approach the boundary from below in any order. -/
theorem subdisc_tendsto {r : ℕ → ℝ} {K : ℕ → NonemptyCompacts ℂ}
    {L : NonemptyCompacts ℂ} (hr : ∀ n, r n < R) (ht : Tendsto r atTop (𝓝 R))
    (hk : ∀ n, (K n : Set ℂ) = φ '' closedBall 0 (r n))
    (hl : (L : Set ℂ) = closure (φ '' ball 0 R)) :
    Tendsto K atTop (𝓝 L) := by
  refine hausdorff_of_eventually_mem hl ?_ ?_
  · intro n
    rw [hk]
    exact image_mono (closedBall_subset_ball (hr n))
  · rintro _ ⟨z,hz,rfl⟩
    filter_upwards [(tendsto_order.mp ht).1 (dist z 0) (mem_ball.mp hz)] with n hn
    change φ z ∈ (K n : Set ℂ)
    rw [hk]
    exact mem_image_of_mem φ (mem_closedBall.mpr hn.le)

private theorem subdisc_radii (hR : 0 < R) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < R) ∧ StrictMono r ∧ Tendsto r atTop (𝓝 R) := by
  let r (n : ℕ) := R - R / (n + 2 : ℝ)
  refine ⟨r,?_,?_,?_⟩
  · intro n
    have h : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨sub_pos.mpr (div_lt_self hR h),sub_lt_self _ (by positivity)⟩
  · intro m n hmn
    have h : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
    exact sub_lt_sub_left (div_lt_div_of_pos_left hR (by positivity) h) _
  · have h : Tendsto (fun n : ℕ => R / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ)
        tendsto_natCast_atTop_atTop)
    simpa only [r,sub_zero] using (tendsto_const_nhds (x := R)).sub h

/-- The subdiscs give the compact sets and uniform diameter bounds in III.3.23.
The lower bound comes from the images of two fixed points of the first disc. -/
theorem subdisc_exhaustion (hR : 0 < R) (hφ : ContinuousOn φ (ball 0 R))
    (hi : InjOn φ (ball 0 R)) (hz : φ 0 = 0) (hb : φ '' ball 0 R ⊆ closedBall 0 M) :
    ∃ (r : ℕ → ℝ) (K : ℕ → NonemptyCompacts ℂ) (L : NonemptyCompacts ℂ) (d : ℝ),
      (∀ n, 0 < r n ∧ r n < R) ∧ StrictMono r ∧ Tendsto r atTop (𝓝 R) ∧
      (∀ n, (K n : Set ℂ) = φ '' closedBall 0 (r n)) ∧
      (L : Set ℂ) = closure (φ '' ball 0 R) ∧ Tendsto K atTop (𝓝 L) ∧
      (∀ n, (0 : ℂ) ∈ K n) ∧ (∀ n, (K n : Set ℂ) ⊆ closedBall 0 M) ∧
      0 < d ∧ ∀ n, d ≤ Metric.diam (K n : Set ℂ) := by
  obtain ⟨r,hr,hm,ht⟩ := subdisc_radii hR
  have hs (n : ℕ) : closedBall (0 : ℂ) (r n) ⊆ ball 0 R :=
    closedBall_subset_ball (hr n).2
  let K (n : ℕ) : NonemptyCompacts ℂ :=
    ⟨⟨φ '' closedBall 0 (r n),
      (isCompact_closedBall _ _).image_of_continuousOn (hφ.mono (hs n))⟩,
      ⟨0,0,mem_closedBall_self (hr n).1.le,hz⟩⟩
  let L : NonemptyCompacts ℂ :=
    ⟨⟨closure (φ '' ball 0 R),((isCompact_closedBall _ _).isBounded.subset hb).isCompact_closure⟩,
      ⟨0,subset_closure ⟨0,mem_ball_self hR,hz⟩⟩⟩
  have h0 (n : ℕ) : (0 : ℂ) ∈ K n := ⟨0,mem_closedBall_self (hr n).1.le,hz⟩
  let z := (r 0 : ℂ)
  have hv (n : ℕ) : z ∈ closedBall (0 : ℂ) (r n) := by
    rw [mem_closedBall_zero_iff,show z = (r 0 : ℂ) from rfl,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (hr 0).1]
    exact hm.monotone (Nat.zero_le n)
  have hne : φ z ≠ 0 := by
    intro he
    exact Complex.ofReal_ne_zero.mpr (hr 0).1.ne'
      (hi (hs 0 (hv 0)) (mem_ball_self hR) (he.trans hz.symm))
  refine ⟨r,K,L,dist (φ z) 0,hr,hm,ht,fun _ => rfl,rfl,?_,h0,?_,dist_pos.mpr hne,?_⟩
  · exact subdisc_tendsto (φ := φ) (fun n => (hr n).2) ht (fun _ => rfl) rfl
  · exact fun n => (image_mono (hs n)).trans hb
  · exact fun n => Metric.dist_le_diam_of_mem (K n).isCompact.isBounded
      (mem_image_of_mem φ (hv n)) (h0 n)

end ANNS.ChapterIII.Dynamics.Perez
