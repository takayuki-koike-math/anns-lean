module

public import ANNSUedaBridge.ExteriorSymmetry
public import Mathlib.Analysis.Complex.AbsMax

/-! # ANNS III.3.23(ii). Uniform convergence through the unit circle

On a symmetric closed subannulus, the error on the inner circle is bounded
by the error on the outer circle. The maximum modulus principle then controls
the whole subannulus. The widths of the individual germs may vary.
-/

@[expose] public section
noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology Classical
open ANNS.AnnularCauchy

namespace ANNS.ChapterIII.Dynamics.CircleKAM

variable {r s ε : ℝ} {F J P Q : ℂ → ℂ} {f k : Circle ≃ₜ Circle}

/-- The representative from the reflection construction, with its prescribed trace. -/
theorem ring_extension_of_join (lim : OuterBranch F r)
    (last : Collar.Extends f J ∧ ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → J z = F z) :
    RingExtension f (extendOuter (joinOuter F J)) r := by
  obtain ⟨a,t,b,c⟩ := last
  have d := lim.join J
  have e := join_outer_extends a b c
  exact ⟨lim.width, extend_outer_extends e, d.reflected_hol e, d.reflected_inj e,
    fun _ hz => d.no_zero e hz⟩

/-- Reflection is nonexpanding on the exterior of the unit disk. -/
theorem reflected_distance {u v : ℂ} (a : 1 < ‖u‖) (b : 1 < ‖v‖) :
    ‖reflectPoint u - reflectPoint v‖ ≤ ‖u - v‖ := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans a).ne'
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans b).ne'
  have eq : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
  rw [reflectPoint,reflectPoint,← map_sub,Complex.norm_conj,eq,norm_div,norm_mul,
    norm_sub_rev v u]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le a.le b.le)

/-- Control on a single outer circle gives control throughout the smaller
symmetric annulus, including its unit circle. -/
theorem reflected_annulus_bound (a : OuterBranch F r) (b : OuterBranch P r)
    (c : RingExtension f (extendOuter (joinOuter F J)) r)
    (d : RingExtension k (extendOuter (joinOuter P Q)) r) (hs : 1 < s) (hr : s < r)
    (bound : ∀ z : ℂ, ‖z‖ = s → ‖F z - P z‖ ≤ ε) {w : ℂ} (hw : w ∈ annulus s⁻¹ s) :
    ‖extendOuter (joinOuter F J) w - extendOuter (joinOuter P Q) w‖ ≤ ε := by
  have sp := zero_lt_one.trans hs
  have cl : closure (annulus s⁻¹ s) ⊆ {z : ℂ | s⁻¹ ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ s} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have rev : r⁻¹ < s⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt sp hr
  have sub : closure (annulus s⁻¹ s) ⊆ annulus r⁻¹ r := fun _ hz =>
    ⟨rev.trans_le (cl hz).1, lt_of_le_of_lt (cl hz).2 hr⟩
  have small : annulus s⁻¹ s ⊆ ball (0 : ℂ) s := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact hz.2
  let D := fun z => extendOuter (joinOuter F J) z - extendOuter (joinOuter P Q) z
  have hD : DiffContOnCl ℂ D (annulus s⁻¹ s) := by
    have x := (c.hol.mono sub).differentiableOn
    have y := (d.hol.mono sub).differentiableOn
    exact ⟨(x.sub y).mono subset_closure,(x.sub y).continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset small)
    hD ?_ (subset_closure hw)
  intro z hz
  obtain ⟨l,u⟩ := cl (frontier_subset_closure hz)
  change s⁻¹ ≤ ‖z‖ at l
  change ‖z‖ ≤ s at u
  unfold D
  rcases u.eq_or_lt with h|h
  · have p : 1 < ‖z‖ := hs.trans_eq h.symm
    rw [extend_outer_eq _ p.le,extend_outer_eq _ p.le,joinOuter,joinOuter,
        ite_eq_left p,ite_eq_left p]
    exact bound _ h
  · have eq : ‖z‖ = s⁻¹ := by
      by_contra ne
      exact hz.2 (mem_interior_iff_mem_nhds.mpr
        ((annulus_open _ _).mem_nhds ⟨lt_of_le_of_ne l (Ne.symm ne),h⟩))
    have sm : ‖z‖ < 1 := eq.trans_lt (inv_lt_one_of_one_lt₀ hs)
    have norm : ‖reflectPoint z‖ = s := by rw [reflectPoint_norm,eq,inv_inv]
    have p : reflectPoint z ∈ annulus 1 r := ⟨hs.trans_eq norm.symm,norm.trans_lt hr⟩
    rw [extend_outer_in _ sm,extend_outer_in _ sm,joinOuter,joinOuter,
        ite_eq_left p.1,ite_eq_left p.1]
    exact (reflected_distance (a.side _ p) (b.side _ p)).trans (bound _ norm)

/-- The original branches need converge only on the outer annulus.
No uniform lower bound for the widths of the trace germs is needed. -/
theorem reflected_convergence {G H : ℕ → ℂ → ℂ} {g : ℕ → Circle ≃ₜ Circle}
    (outer : ∀ᶠ i in atTop, OuterBranch (G i) r) (lim : OuterBranch F r)
    (conv : TendstoLocallyUniformlyOn G F atTop (annulus 1 r))
    (ext : ∀ᶠ i in atTop, Collar.Extends (g i) (H i) ∧
      ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → H i z = G i z)
    (last : Collar.Extends f J ∧ ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t → J z = F z) :
    TendstoLocallyUniformlyOn (fun i => extendOuter (joinOuter (G i) (H i)))
      (extendOuter (joinOuter F J)) atTop (annulus r⁻¹ r) ∧
    TendstoUniformly (fun i => (g i : Circle → Circle)) f atTop := by
  have hf := ring_extension_of_join lim last
  have estimate (s : ℝ) (hs : 1 < s) (hr : s < r) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, ∀ w ∈ annulus s⁻¹ s,
        dist (extendOuter (joinOuter F J) w) (extendOuter (joinOuter (G i) (H i)) w) < ε := by
    have sub : sphere (0 : ℂ) s ⊆ annulus 1 r := by
      intro z hz
      have eq := mem_sphere_zero_iff_norm.mp hz
      exact ⟨hs.trans_eq eq.symm,eq.trans_lt hr⟩
    have u := (tendstoLocallyUniformlyOn_iff_forall_isCompact (annulus_open 1 r)).mp
      conv _ sub (isCompact_sphere _ _)
    filter_upwards [outer,ext,Metric.tendstoUniformlyOn_iff.mp u _ (half_pos he)]
      with i a b h w hw
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (reflected_annulus_bound lim a hf (ring_extension_of_join a b)
      hs hr ?_ hw) (half_lt_self he)
    intro z hz
    have p := h z (mem_sphere_zero_iff_norm.mpr hz)
    rw [dist_eq_norm] at p
    exact p.le
  constructor
  · apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε he w hw
    have rp := zero_lt_one.trans lim.width
    have wp := (inv_pos.mpr rp).trans hw.1
    have m : ‖w‖⁻¹ < r := (inv_lt_comm₀ wp rp).mpr hw.1
    obtain ⟨s,b,hr⟩ := exists_between (max_lt lim.width (max_lt hw.2 m))
    obtain ⟨hs,a⟩ := max_lt_iff.mp b
    obtain ⟨u,v⟩ := max_lt_iff.mp a
    have z : w ∈ annulus s⁻¹ s := ⟨(inv_lt_comm₀ (zero_lt_one.trans hs) wp).mpr v,u⟩
    exact ⟨_,mem_nhdsWithin_of_mem_nhds ((annulus_open _ _).mem_nhds z),estimate s hs hr ε he⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    obtain ⟨s,hs,hr⟩ := exists_between lim.width
    filter_upwards [outer,ext,estimate s hs hr ε he] with i a b h z
    have p : (z:ℂ) ∈ annulus s⁻¹ s := by
      change s⁻¹ < ‖(z:ℂ)‖ ∧ ‖(z:ℂ)‖ < s
      rw [Circle.norm_coe]
      exact ⟨inv_lt_one_of_one_lt₀ hs,hs⟩
    have q := h _ p
    rw [hf.trace.agrees,(ring_extension_of_join a b).trace.agrees] at q
    exact q

end ANNS.ChapterIII.Dynamics.CircleKAM
