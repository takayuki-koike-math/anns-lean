module

public import ANNS.ChapterIII.CupScaledSecant

/-! # Normalized affine relations forced by collisions of retracted secants

Normalize the coefficients before passing to the ultrafilter limit.
This keeps a nonzero relation even if the points approach each other
much faster than the mesh tends to zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology

namespace ANNS.ChapterIII.IntersectionCup.Scaled

variable {ι J : Type} [Fintype J] {l : Ultrafilter ι} {c : ι → J → ℝ}

/-- Compactness of the coefficient sphere avoids any lower bound on the
norm of the original relation. -/
theorem normalized_limit (hc : ∀ᶠ i in (l : Filter ι), c i ≠ 0) :
    ∃ d : J → ℝ, ‖d‖ = 1 ∧
      Tendsto (fun i => ‖c i‖⁻¹ • c i) (l : Filter ι) (𝓝 d) := by
  let w (i : ι) := ‖c i‖⁻¹ • c i
  have hm : ∀ᶠ i in (l : Filter ι), w i ∈ Metric.sphere (0 : J → ℝ) 1 := by
    filter_upwards [hc] with i hi
    have hp : 0 < ‖c i‖ := norm_pos_iff.mpr hi
    unfold w
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  obtain ⟨d,hd,ht⟩ := (isCompact_sphere (0 : J → ℝ) 1).ultrafilter_le_nhds' (l.map w) hm
  exact ⟨d,by simpa only [Metric.mem_sphere,dist_zero_right] using hd,ht⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a y z : ι → E} {v : ι → J → E} {u : J → E} {t : ι → ℝ}
  {G : E → E} {x : E} {D : E →L[ℝ] E}

private theorem scaled_difference (c : J → ℝ) (a y z : E) (v : J → E) (t : ℝ)
    (hc : ∑ j, c j = 0) (he : y - z = ∑ j, c j • v j) :
    (t * ‖c‖)⁻¹ • (y - z) =
      ∑ j, (‖c‖⁻¹ * c j) • (t⁻¹ • (v j - a)) := by
  have h : ∑ j, c j • (v j - a) = y - z := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hc,zero_smul,sub_zero,he]
  rw [← h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,smul_smul,mul_inv_rev]
  congr 1
  ring

/-- The projected secants give a limiting affine relation with unit norm,
keeping both eventual signs and consequently every eventual zero. -/
theorem collision_signs
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) (l : Filter ι) (𝓝 (u j)))
    (hG : HasStrictFDerivAt G D x) (hfix : ∀ j, D (u j) = u j)
    (hy : Tendsto y (l : Filter ι) (𝓝 x)) (hz : Tendsto z (l : Filter ι) (𝓝 x))
    (he : ∀ᶠ i in (l : Filter ι), G (y i) = G (z i))
    (hc : ∀ᶠ i in (l : Filter ι),
      c i ≠ 0 ∧ ∑ j, c i j = 0 ∧ y i - z i = ∑ j, c i j • v i j) :
    ∃ d : J → ℝ, ‖d‖ = 1 ∧ ∑ j, d j = 0 ∧ (∑ j, d j • u j) = 0 ∧
      ∀ j, ((∀ᶠ i in (l : Filter ι), 0 ≤ c i j) → 0 ≤ d j) ∧
           ((∀ᶠ i in (l : Filter ι), c i j ≤ 0) → d j ≤ 0) := by
  obtain ⟨d,hd,hdlim⟩ := normalized_limit (hc.mono fun _ h => h.1)
  have hdj (j : J) :
      Tendsto (fun i => ‖c i‖⁻¹ * c i j) (l : Filter ι) (𝓝 (d j)) :=
    tendsto_pi_nhds.mp hdlim j
  refine ⟨d,hd,?_,?_,fun j => ⟨?_,?_⟩⟩
  · have hs := tendsto_finsetSum Finset.univ (fun j _ => hdj j)
    refine tendsto_nhds_unique (hs.congr' ?_) tendsto_const_nhds
    filter_upwards [hc] with i hi
    rw [← Finset.mul_sum,hi.2.1,mul_zero]
  · have ha : ∀ᶠ i in (l : Filter ι), 0 < t i * ‖c i‖ :=
      (ht.and hc).mono fun _ h => mul_pos h.1 (norm_pos_iff.mpr h.2.1)
    have hv' : Tendsto (fun i => (t i * ‖c i‖)⁻¹ • (y i - z i)) (l : Filter ι)
        (𝓝 (∑ j, d j • u j)) := by
      refine (tendsto_finsetSum Finset.univ (fun j _ => (hdj j).smul (hv j))).congr' ?_
      filter_upwards [hc] with i hi
      exact (scaled_difference (c i) (a i) (y i) (z i) (v i) (t i) hi.2.1 hi.2.2).symm
    have h := secant_zero hG ha hy hz hv' he
    simpa only [map_sum,map_smul,hfix] using h
  · intro h
    exact ge_of_tendsto (hdj j) (h.mono fun _ hi =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hi)
  · intro h
    exact le_of_tendsto (hdj j) (h.mono fun _ hi =>
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hi)

theorem collision
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) (l : Filter ι) (𝓝 (u j)))
    (hG : HasStrictFDerivAt G D x) (hfix : ∀ j, D (u j) = u j)
    (hy : Tendsto y (l : Filter ι) (𝓝 x)) (hz : Tendsto z (l : Filter ι) (𝓝 x))
    (he : ∀ᶠ i in (l : Filter ι), G (y i) = G (z i))
    (hc : ∀ᶠ i in (l : Filter ι),
      c i ≠ 0 ∧ ∑ j, c i j = 0 ∧ y i - z i = ∑ j, c i j • v i j) :
    ∃ d : J → ℝ, d ≠ 0 ∧ ∑ j, d j = 0 ∧ (∑ j, d j • u j) = 0 ∧
      ∀ j, ((∀ᶠ i in (l : Filter ι), 0 ≤ c i j) → 0 ≤ d j) ∧
           ((∀ᶠ i in (l : Filter ι), c i j = 0) → d j = 0) := by
  obtain ⟨d,hd,hs,hu,hj⟩ := collision_signs ht hv hG hfix hy hz he hc
  refine ⟨d,norm_pos_iff.mp (hd.symm ▸ zero_lt_one),hs,hu,fun j => ⟨(hj j).1,?_⟩⟩
  intro h
  exact le_antisymm ((hj j).2 (h.mono fun _ e => e.le)) ((hj j).1 (h.mono fun _ e => e.ge))

end ANNS.ChapterIII.IntersectionCup.Scaled
