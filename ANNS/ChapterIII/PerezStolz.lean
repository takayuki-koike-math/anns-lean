module

public import ANNS.ChapterIII.PerezBoundaryOrbit
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # ANNS III.3.28. Non-tangential sequences in fixed rescaled coordinates

The half-disc does not depend on the scale. After rescaling by the excess
radius, every sequence in a fixed Stolz angle stays in a compact subset.
-/

@[expose] public section
noncomputable section
open Function Set Filter Metric MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez
namespace Zoom

def point (y : Circle) (d : ℝ) (t : ℂ) : ℂ := (1 + (d : ℂ) * t) * y

def half (C : ℝ) : Set ℂ := {z : ℂ | 0 < z.re} ∩ ball 0 (C + 1)

def core (C : ℝ) : Set ℂ := {z : ℂ | (1 : ℝ)/2 ≤ z.re} ∩ closedBall 0 C

theorem half_open (C : ℝ) : IsOpen (half C) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball

theorem half_preconnected (C : ℝ) : IsPreconnected (half C) := by
  have hc : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_gt Complex.reLm.isLinear 0
  exact (hc.inter (convex_ball _ _)).isPreconnected

theorem core_compact (C : ℝ) : IsCompact (core C) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re)

theorem core_subset (C : ℝ) : core C ⊆ half C := by
  rintro z ⟨hz,hz'⟩
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hz,
    closedBall_subset_ball (lt_add_one C) hz'⟩

theorem outer {C d : ℝ} {t : ℂ} (y : Circle) (hd : 0 < d) (ht : t ∈ half C) :
    1 < ‖point y d t‖ ∧ ‖point y d t‖ ≤ 1 + d * (C+1) := by
  rw [point,norm_mul,Circle.norm_coe,mul_one]
  constructor
  · refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact lt_add_of_pos_right _ (mul_pos hd ht.1)
  · apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (by simpa only [dist_zero_right] using (mem_ball.mp ht.2).le) hd.le) _

theorem brings_into_core {C : ℝ} {z : ℂ} {y : Circle}
    (hz : 1 < ‖z‖) (ha : dist z y ≤ C * (‖z‖ - 1))
    (hs : (‖z‖ - 1) * C ^ 2 < 1) :
    ∃ t ∈ core C, point y (‖z‖ - 1) t = z := by
  let d := ‖z‖ - 1
  have hd : 0 < d := sub_pos.mpr hz
  have hD : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hY : (y : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe];exact one_ne_zero)
  let t : ℂ := (z - y) / ((d : ℂ) * y)
  have ht : ‖t‖ ≤ C := by
    unfold t
    rw [norm_div,norm_mul,Circle.norm_coe,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_le_iff₀ hd,← dist_eq_norm]
    exact ha
  have hp : point y d t = z := by
    unfold point t
    field_simp
    ring
  refine ⟨t,⟨?_,by rwa [mem_closedBall,dist_zero_right]⟩,hp⟩
  have ha' : ‖1 + (d : ℂ)*t‖ ^ 2 = (1+d) ^ 2 := by
    have he : ‖point y d t‖ = 1+d := by rw [hp];dsimp [d];ring
    rw [point,norm_mul,Circle.norm_coe,mul_one] at he
    rw [he]
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,one_mul,Complex.conj_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.normSq_eq_norm_sq,norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hd] at ha'
  have he : d * ‖t‖ ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg t) ht 2) hd.le).trans hs.le
  change (1:ℝ)/2 ≤ t.re
  apply le_of_mul_le_mul_left _ hd
  nlinarith [mul_le_mul_of_nonneg_left he hd.le]

end Zoom


def AlongRadius (h : ℂ → ℂ) (y : Circle) (a : ℂ) : Prop :=
  Tendsto (fun r : ℝ => h ((r:ℂ) * y)) (𝓝[>] 1) (𝓝 a)

namespace Zoom

variable {C : ℝ} {y : Circle} {a : ℂ} {d : ℕ → ℝ}

theorem limit_real {f : ℂ → ℂ} (hr : AlongRadius f y a)
    (hd : ∀ i, 0 < d i) (hl : Tendsto d atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => f (point y (d i) x)) atTop (𝓝 a) := by
  have ht : Tendsto (fun i => 1 + d i * x) atTop (𝓝[>] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => ?_⟩
    · simpa only [zero_mul,add_zero] using! (hl.mul_const x).const_add (1:ℝ)
    · exact lt_add_of_pos_right _ (mul_pos (hd i) hx)
  unfold AlongRadius at hr
  simpa only [Function.comp_def, Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul,point] using hr.comp ht

theorem normal_limit {f g : ℂ → ℂ} (hC : 1 < C) (hr : AlongRadius f y a)
    (hd : ∀ i, 0 < d i) (hl : Tendsto d atTop (𝓝 0))
    (hg : AnalyticOnNhd ℂ g (half C))
    (ht : TendstoLocallyUniformlyOn (fun i t => f (point y (d i) t)) g atTop (half C)) :
    EqOn g (fun _ => a) (half C) := by
  have h1 : (1:ℂ) ∈ half C := by
    refine ⟨by simp,?_⟩
    rw [mem_ball,dist_zero_right,norm_one]
    linarith
  apply hg.eqOn_of_preconnected_of_frequently_eq
    (fun _ _ => analyticAt_const) (half_preconnected C) h1
  have hs : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_one] using
        ((Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun he => (show (1:ℝ) < x from hx).ne'
        (Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using
          (show (x:ℂ) = 1 from he)))
  apply hs.frequently
  apply Eventually.frequently
  filter_upwards [hs.eventually ((half_open C).mem_nhds h1 |> mem_nhdsWithin_of_mem_nhds),
    self_mem_nhdsWithin] with x hx hx'
  exact tendsto_nhds_unique (ht.tendsto_at hx)
    (limit_real hr hd hl (zero_lt_one.trans (show (1:ℝ) < x from hx')))


theorem uniform_subsequence {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : ExteriorHolomorphic K h) (hC : 1 < C) (hr : AlongRadius h y a)
    {B r : ℝ} (hb : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → h z ∈ ball 0 B)
    (hd : ∀ i, 0 < d i) (hl : Tendsto d atTop (𝓝 0))
    (hs : ∀ i, 1 + d i * (C+1) < r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (fun i t => h (point y (d (φ i)) t)) (fun _ => a)
        atTop (core C) := by
  let F := fun (i : ℕ) (z : ℂ) => h (point y (d i) z)
  have ha : ∀ i, AnalyticOnNhd ℂ (F i) (half C) := by
    intro i t ht
    have ho := (outer y (hd i) ht).1
    have he : AnalyticAt ℂ (point y (d i)) t :=
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
    exact (hh.regular _ (hh.toExterior.source_iff.mpr ho)).comp he
  have hu (S : Set ℂ) (hS : S ⊆ half C) (_ : IsCompact S) :
      ∃ B : ℝ, ∀ i, ∀ t ∈ S, ‖F i t‖ ≤ B := by
    refine ⟨B,fun i t ht => ?_⟩
    obtain ⟨h₁,h₂⟩ := outer y (hd i) (hS ht)
    have he := hb _ h₁ (h₂.trans_lt (hs i))
    rw [mem_ball,dist_zero_right] at he
    exact he.le
  obtain ⟨g,φ,hφ,hg,ht⟩ := Uniformization.montel (half_open C) ha hu
  have hlim := normal_limit hC hr (fun i => hd (φ i)) (hl.comp hφ.tendsto_atTop) hg ht
  have he := (tendstoLocallyUniformlyOn_iff_forall_isCompact (half_open C)).mp ht
    (core C) (core_subset C) (core_compact C)
  refine ⟨φ,hφ,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with i hi t ht'
  rw [← (show g t = a from hlim (core_subset C ht'))]
  exact hi t ht'

end Zoom


variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    {y : Circle} {a : ℂ} {s : ℕ → ℂ}

theorem AlongRadius.angular (hr : AlongRadius h y a) (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (ha : Angular y s) :
    Tendsto (fun i => h (s i)) atTop (𝓝 a) := by
  obtain ⟨B,hB⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hk.isBounded
  obtain ⟨r,hR,hb⟩ := hh.toExterior.outer_collar isOpen_ball hB
  obtain ⟨ht,C,hC,hA⟩ := ha
  let d := fun i => ‖s i‖ - 1
  have hl : Tendsto d atTop (𝓝 0) := by
    simpa only [Circle.norm_coe,sub_self] using! ht.norm.sub_const (1:ℝ)
  have hs : ∀ᶠ i in atTop, 1 + d i * (C+1) < r := by
    have he : Tendsto (fun i => 1 + d i * (C+1)) atTop (𝓝 (1:ℝ)) := by
      simpa only [zero_mul,add_zero] using! (hl.mul_const (C+1)).const_add (1:ℝ)
    exact he.eventually (gt_mem_nhds hR)
  have hd : ∀ᶠ i in atTop, d i * C^2 < 1 := by
    have he : Tendsto (fun i => d i * C^2) atTop (𝓝 0) := by
      simpa only [zero_mul] using! hl.mul_const (C^2)
    exact he.eventually (gt_mem_nhds zero_lt_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hbad
  have hfail : ∃ᶠ i in atTop, ¬ dist (h (s i)) a < ε := not_eventually.mp hbad
  obtain ⟨ψ,hψ,hψ'⟩ := extraction_of_frequently_atTop
    (hfail.and_eventually (hA.and (hs.and hd)))
  have hd' : ∀ i, 0 < d (ψ i) := fun i => sub_pos.mpr (hψ' i).2.1.1
  have hs' : ∀ i, 1 + d (ψ i) * (C+1) < r := fun i => (hψ' i).2.2.1
  obtain ⟨φ,_,hu⟩ := Zoom.uniform_subsequence hh hC hr hb hd' (hl.comp hψ.tendsto_atTop) hs'
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  obtain ⟨hne,⟨hz,hz'⟩,_,hs''⟩ := hψ' (φ i)
  obtain ⟨t,ht',he⟩ := Zoom.brings_into_core hz hz' hs''
  apply hne
  rw [← he,dist_comm]
  exact hi t ht'

theorem AlongRadius.frontier (hr : AlongRadius h y a) (hh : Exterior K h)
    (hn : K.Nonempty) : a ∈ frontier K := by
  have ht : Tendsto (fun r : ℝ => ‖(r:ℂ) * y‖) (𝓝[>] 1) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ => ‖(r:ℂ) * y‖) := by fun_prop
    simpa only [Complex.ofReal_one,one_mul,Circle.norm_coe] using!
      ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
  have hx : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < ‖(r:ℂ) * y‖ := by
    filter_upwards [self_mem_nhdsWithin] with r hr'
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_lt_of_le (show 1 < r from hr') (le_abs_self _)
  have he : Tendsto (fun r : ℝ => infDist (h ((r:ℂ) * y)) K) (𝓝[>] 1) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r,hr',ht'⟩ := hh.lemma_3_21_i hn hε
    filter_upwards [ht.eventually (gt_mem_nhds hr'),hx] with r' h₁ h₂
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg infDist_nonneg]
    exact ht' _ h₂ h₁
  unfold AlongRadius at hr
  rw [frontier_eq_closure_inter_closure]
  refine ⟨(mem_closure_iff_infDist_zero hn).mpr ?_,?_⟩
  · exact tendsto_nhds_unique (((continuous_infDist_pt K).tendsto _).comp hr) he
  · exact isClosed_closure.mem_of_tendsto hr (hx.mono fun _ hi => subset_closure (hh.avoids hi))


/-- This removes the angular-limit hypothesis from the measure construction
as soon as ordinary radial limits are known to exist almost everywhere. -/
theorem boundary_values_of_radial {ν : Measure Circle}
    (hh : ExteriorHolomorphic K h) (hk : IsCompact K) (hn : K.Nonempty)
    (hr : ∀ᵐ y ∂ν, ∃ a, AlongRadius h y a) :
    ∃ p : Circle → frontier K, BoundaryValues h ν p := by
  classical
  have hf : (frontier K).Nonempty := nonempty_frontier_iff.mpr ⟨hn,hk.ne_univ⟩
  let a₀ : frontier K := ⟨hf.choose,hf.choose_spec⟩
  let P := fun (y : Circle) (p : frontier K) => AlongRadius h y p.val
  let p := fun y => if he : ∃ b, P y b then he.choose else a₀
  refine ⟨p,?_⟩
  filter_upwards [hr] with y hy
  obtain ⟨b,hb⟩ := hy
  have hp : ∃ c, P y c := ⟨⟨b,hb.frontier hh.toExterior hn⟩,hb⟩
  have hpy : AlongRadius h y (p y).val := by
    simp only [p,dite_eq_left hp]
    exact hp.choose_spec
  exact fun _ hs => hpy.angular hh hk hs

end ANNS.ChapterIII.Dynamics.Perez
