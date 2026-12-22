module

public import ANNS.ChapterIII.PerezExteriorLimit

/-! # ANNS III.3.23(i). Recovering a preimage from the reciprocal inverse

At a cluster value b in the open disk of reciprocal inverses at y,
the limiting regular part satisfies A(b) = b y. As A(0) ≠ 0, this
produces a finite point in the exterior mapping to y.
-/

@[expose] public section
noncomputable section

open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {h : ℕ → OpenPartialHomeomorph ℂ ℂ}
    {A : ℂ → ℂ} {y b : ℂ}

theorem recover_preimage (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (ha : AnalyticOnNhd ℂ A (ball 0 1)) (hn : A 0 ≠ 0)
    (hr : TendstoLocallyUniformlyOn (fun i => regularPart (h i)) A atTop (ball 0 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hy : ∀ i, y ∈ (h (φ i)).target)
    (hc : Tendsto (fun i => ((h (φ i)).symm y)⁻¹) atTop (𝓝 b)) (hb : ‖b‖ < 1) :
    y ∈ (fun z : ℂ => z * A z⁻¹) '' {z : ℂ | 1 < ‖z‖} := by
  let u := fun i => ((h (φ i)).symm y)⁻¹
  have hu : Tendsto u atTop (𝓝 b) := hc
  have h0 : b ∈ ball (0 : ℂ) 1 := by simpa using hb
  obtain ⟨r,rp,rs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds h0)
  have he := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hr
    _ rs (isCompact_closedBall b r)
  have hl : Tendsto (fun i => regularPart (h (φ i)) (u i)) atTop (𝓝 (A b)) := by
    have hv := (ha b h0).continuousAt.tendsto.comp hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu.eventually (closedBall_mem_nhds b rp),
      hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp he (ε/2) (by positivity)),
      Metric.tendsto_nhds.mp hv (ε/2) (by positivity)] with i hi hi' hi''
    rw [dist_comm]
    apply lt_of_le_of_lt (dist_triangle _ (A (u i)) _)
    have h1 : dist (A (u i)) (A b) < ε/2 := hi''
    rw [dist_comm] at h1
    exact (add_lt_add h1 (hi' _ hi)).trans_le (by linarith)
  have hid : A b = b * y := by
    apply tendsto_nhds_unique hl
    apply (hu.mul_const y).congr'
    refine Eventually.of_forall fun i => ?_
    have hi := (hh (φ i)).toExterior.source_iff.mp ((h (φ i)).map_target (hy i))
    have hne : (h (φ i)).symm y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hi)
    simp only [u, regularPart_eval _ (inv_ne_zero hne), inv_inv, (h (φ i)).right_inv (hy i)]
  have hne : b ≠ 0 := by
    intro heq
    rw [heq,zero_mul] at hid
    exact hn hid
  refine ⟨b⁻¹, ?_, ?_⟩
  · change 1 < ‖b⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hne)).mpr hb
  · change b⁻¹ * A (b⁻¹)⁻¹ = y
    rw [inv_inv, hid, inv_mul_cancel_left₀ hne]

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
