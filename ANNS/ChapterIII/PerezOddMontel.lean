module

public import ANNS.ChapterIII.PerezOddTail
public import ANNS.ChapterIII.RiemannMapMontel
public import ANNS.ChapterIII.RiemannMapHurwitz
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # ANNS III.3.23(i). Normal families of exterior maps

Apply Montel to the regular parts on the unit disk. Convergence at zero
retains the leading coefficient. A positive lower bound on its modulus
precludes a constant limit, so Hurwitz gives an injective exterior limit.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {M d : ℝ} {A : ℂ → ℂ} {K : ℕ → Set ℂ} {h : ℕ → OpenPartialHomeomorph ℂ ℂ}

theorem exterior_preconnected : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  let g : ℂ × ℝ → ℂ := fun p => p.2 • p.1
  have he : {z : ℂ | 1 < ‖z‖} = g '' (sphere (0 : ℂ) 1 ×ˢ Ioi 1) := by
    ext z
    constructor
    · intro hz
      have ht := zero_lt_one.trans (show 1 < ‖z‖ from hz)
      refine ⟨(‖z‖⁻¹ • z, ‖z‖), ⟨?_, hz⟩, smul_inv_smul₀ ht.ne' z⟩
      change ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1
      simp [ht.ne']
    rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    have h1 : ‖u‖ = 1 := by simpa using hu
    change 1 < t at ht
    change 1 < ‖t • u‖
    simpa [norm_smul,h1,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht)] using ht
  rw [he]
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact ((isPreconnected_sphere hd (0 : ℂ) 1).prod isPreconnected_Ioi).image g
    (continuous_snd.smul continuous_fst).continuousOn

private theorem inv_inside {z : ℂ} (hz : 1 < ‖z‖) : z⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

theorem exterior_nonconstant (ha : ContinuousAt A 0) (hn : A 0 ≠ 0) (b : ℂ) :
    ¬ EqOn (fun z : ℂ => z * A z⁻¹) (fun _ => b) {z : ℂ | 1 < ‖z‖} := by
  intro hc
  have ht : Tendsto A (𝓝[≠] 0) (𝓝 0) := by
    have ht' : Tendsto (fun t : ℂ => t * b) (𝓝 0) (𝓝 0) := by
      simpa using (show ContinuousAt (fun t : ℂ => t * b) 0 from
        continuousAt_id.mul_const b).tendsto
    apply (ht'.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0 : ℂ) zero_lt_one)] with t nt ht
    have hne : t ≠ 0 := nt
    have hi : 1 < ‖t⁻¹‖ := by
      rw [mem_ball,dist_zero_right] at ht
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hne)).mpr ht
    have he : t⁻¹ * A (t⁻¹)⁻¹ = b := hc hi
    rw [← he, inv_inv, mul_inv_cancel_left₀ hne]
  exact hn (tendsto_nhds_unique (ha.tendsto.mono_left nhdsWithin_le_nhds) ht)

theorem exterior_convergence
    (ht : TendstoLocallyUniformlyOn (fun i => regularPart (h i)) A atTop (ball 0 1)) :
    TendstoLocallyUniformlyOn (fun i z => h i z)
      (fun z : ℂ => z * A z⁻¹) atTop {z : ℂ | 1 < ‖z‖} := by
  have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro S hS hcomp
  have nn (z : ℂ) (hz : z ∈ S) : z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖z‖ from hS hz))
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) S := continuousOn_id.inv₀ nn
  have hb : (fun z : ℂ => z⁻¹) '' S ⊆ ball (0 : ℂ) 1 :=
    image_subset_iff.mpr fun _ hz => inv_inside (hS hz)
  have ht' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp ht _ hb
    (hcomp.image_of_continuousOn hi)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp (hcomp.isBounded.insert 0)
  have hr : 0 < R := by simpa using hR (mem_insert 0 S)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht' _ (div_pos hε hr)] with i hi' z hz
  have hd := hi' z⁻¹ ⟨z,hz,rfl⟩
  rw [dist_eq_norm] at hd
  have he : h i z = z * regularPart (h i) z⁻¹ := by
    rw [regularPart_eval (h i) (inv_ne_zero (nn z hz)),inv_inv,mul_inv_cancel_left₀ (nn z hz)]
  have hr' : ‖z‖ < R := by simpa using hR (mem_insert_of_mem 0 hz)
  rw [dist_eq_norm,he,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right hr'.le (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' hr).mp hd)

theorem exterior_montel (hh : ∀ i, ExteriorHolomorphic (K i) (h i))
    (hk : ∀ i, 0 ∈ K i) (hs : ∀ i, K i ⊆ closedBall 0 M)
    (hd : 0 < d) (hl : ∀ i, d ≤ ‖regularPart (h i) 0‖) :
    ∃ (A : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ AnalyticOnNhd ℂ A (ball 0 1) ∧
      d ≤ ‖A 0‖ ∧ ‖A 0‖ ≤ M ∧
      TendstoLocallyUniformlyOn (fun i => regularPart (h (φ i))) A atTop (ball 0 1) ∧
      AnalyticOnNhd ℂ (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} ∧
      InjOn (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} ∧
      TendstoLocallyUniformlyOn (fun i z => h (φ i) z)
        (fun z : ℂ => z * A z⁻¹) atTop {z : ℂ | 1 < ‖z‖} := by
  have hr i := ((hh i).regularPart_unit (hk i)).1
  have hbd (i : ℕ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : ‖regularPart (h i) t‖ ≤ M := by
    apply le_of_forall_pos_le_add
    intro ε hε
    exact (hh i).toExterior.disk_bound ((hs i).trans
      (closedBall_subset_ball (lt_add_of_pos_right M hε))) (hr i)
      (fun t _ => regularPart_eval (h i)) ht
  obtain ⟨A,φ,hφ,ha,ht⟩ := Uniformization.montel isOpen_ball
    (F := fun i => regularPart (h i)) (fun i => (hr i).analyticOnNhd isOpen_ball)
    (fun _ hS _ => ⟨M,fun i t ht => hbd i t (hS ht)⟩)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hinf := (ht.tendsto_at h0).norm
  have hL : d ≤ ‖A 0‖ := ge_of_tendsto hinf (Eventually.of_forall (fun i => hl (φ i)))
  have hU : ‖A 0‖ ≤ M := le_of_tendsto hinf (Eventually.of_forall (fun i => hbd (φ i) 0 h0))
  have ht' := exterior_convergence (h := h ∘ φ) ht
  have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => z * A z⁻¹) {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have hn := norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖z‖ from hz))
    exact analyticAt_id.mul ((ha _ (inv_inside hz)).comp (analyticAt_id.inv hn))
  refine ⟨A,φ,hφ,ha,hL,hU,ht,hf,?_,ht'⟩
  apply Uniformization.injective_limit ho exterior_preconnected _ _ hf
    (exterior_nonconstant (ha 0 h0).continuousAt (norm_pos_iff.mp (hd.trans_le hL))) ht'
  · exact fun i z hz => (hh (φ i)).regular z ((hh (φ i)).toExterior.source_iff.mpr hz)
  · exact fun i => (h (φ i)).injOn.mono fun z hz => (hh (φ i)).toExterior.source_iff.mpr hz

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
