module

public import Oka.CommonDenominator
public import Oka.LocalGraph

/-! A local power estimate for a principal zero set, by Weierstrass preparation on parallel lines. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Metric

theorem product_bound (s : Multiset ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ y ∈ s, a ≤ b * ‖y‖) :
    a ^ s.card ≤ b ^ s.card * ‖(s.map (fun y => (0 : ℂ)-y)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    have hh := mul_le_mul (h y (Multiset.mem_cons_self ..))
      (ih fun t ht => h t (Multiset.mem_cons_of_mem ht)) (pow_nonneg ha _)
      (mul_nonneg hb (norm_nonneg _))
    rw [Multiset.card_cons,pow_succ',pow_succ',Multiset.map_cons,Multiset.prod_cons,
      norm_mul,zero_sub,norm_neg]
    exact hh.trans_eq (by ring)

theorem root_product_bound {P : ℂ[X]} (hp : P.Monic) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ y, P.eval y = 0 → a ≤ b * ‖y‖) :
    a ^ P.natDegree ≤ b ^ P.natDegree * ‖P.eval 0‖ := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hp,
    (IsAlgClosed.splits P).natDegree_eq_card_roots]
  exact product_bound _ _ _ ha hb fun y hy => h y ((mem_roots hp.ne_zero).mp hy)

theorem regular_line {p : V} {d : V → ℂ} (hd : AnalyticAt ℂ d p)
    (hn : ¬ ∀ᶠ x in 𝓝 p, d x = 0) :
    ∃ v : V, ¬ ∀ᶠ t in 𝓝 (0 : ℂ), d (p + t • v) = 0 := by
  obtain ⟨v,r,hr,hr2,he⟩ := Extension.circle_avoiding hd hn (M := 0)
    (f := fun _ => 0) (Eventually.of_forall (fun _ _ => ⟨analyticAt_const,le_of_eq norm_zero⟩))
  obtain ⟨ha,hb⟩ := he.self_of_nhds
  have hg : AnalyticOnNhd ℂ (fun t : ℂ => d (p + t • v)) (ball 0 2) := fun t ht =>
    (ha t ht).1.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  refine ⟨v,fun h => ?_⟩
  have hS : (r : ℂ) ∈ sphere 0 r := by simp [abs_of_pos hr]
  exact hb _ hS (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) h
      (closedBall_subset_ball hr2 (sphere_subset_closedBall hS)))

variable [FiniteDimensional ℂ V]

theorem vertical_estimate {D G : V × ℂ → ℂ} (hD : AnalyticAt ℂ D 0)
    (h0 : D 0 = 0) (hn : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), D (0,t) = 0)
    (hG : AnalyticAt ℂ G 0) (he : ∀ᶠ z in 𝓝 (0 : V × ℂ), D z = 0 → G z = 0) :
    ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 ≤ K ∧ ∀ᶠ x in 𝓝 (0 : V), ‖G (x,0)‖^m ≤ K * ‖D (x,0)‖ := by
  obtain ⟨P⟩ := Preparation.exists_germPreparation D hD hn
  let c := fun k : Fin (P.degree+1) => fun x => P.coefficient x k
  have hc (k) : AnalyticAt ℂ (c k) 0 := P.coefficient_analytic _
  have ht (x) : c (Fin.last P.degree) x = 1 := P.leading_one _
  have hp : ∀ᶠ z in 𝓝 (0 : V × ℂ), D z = P.unit z * polynomialFamily c z := by
    filter_upwards [P.factorization] with z hz
    rw [coefficientPolynomial_eval_sum, Finset.sum_range] at hz
    rw [polynomialFamily_eq_sum]
    exact hz
  have hcentral (y) : polynomialFamily c (0,y) = y ^ P.degree := by
    rw [polynomialFamily_eq_sum, Fin.sum_univ_castSucc, ht, one_mul, Fin.val_last]
    have h' (j : Fin P.degree) : c j.castSucc 0 = 0 := P.lower_zero _ j.isLt
    simp only [h',zero_mul,Finset.sum_const_zero,zero_add]
  have hm : 0 < P.degree := by
    have h := hp.self_of_nhds
    rw [h0,eq_comm,mul_eq_zero,or_iff_right P.unit_nonzero] at h
    change polynomialFamily c (0,0) = 0 at h
    rw [hcentral] at h
    exact Nat.pos_of_ne_zero (fun hn => by simp [hn] at h)
  obtain ⟨L,S,hS,hL⟩ := hG.contDiffAt.exists_lipschitzOnWith
  have hroots := all_roots_near hc ht (B := fun z => z ∈ S ∧ (D z = 0 → G z = 0) ∧
    D z = P.unit z * polynomialFamily c z) (by
      intro y hy
      rw [hcentral] at hy
      rw [eq_zero_of_pow_eq_zero hy]
      exact Eventually.and hS (he.and hp))
  let M := ‖(P.unit 0)⁻¹‖ + 1
  have hu : ∀ᶠ z in 𝓝 (0 : V × ℂ), ‖(P.unit z)⁻¹‖ < M :=
    (P.unit_analytic.continuousAt.inv₀ P.unit_nonzero).norm.eventually_lt_const
      (lt_add_one _)
  have hne := P.unit_analytic.continuousAt.eventually_ne P.unit_nonzero
  have hT : Tendsto (fun x : V => (x,(0 : ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨P.degree, (L : ℝ)^P.degree * M,hm,by unfold M; positivity,?_⟩
  filter_upwards [hroots,hT.eventually hu,hT.eventually hne,hT.eventually hp,hT.eventually hS]
    with x hx hux hnx hpx hsx
  obtain ⟨hmon,hdeg⟩ := family_monic ht x
  have hr (y) (hy : (family c x).eval y = 0) : ‖G (x,0)‖ ≤ (L : ℝ) * ‖y‖ := by
    obtain ⟨hs,hg,h⟩ := hx y hy
    have hg' := hg (h.trans (mul_eq_zero_of_right _ hy))
    simpa [hg', Prod.dist_eq] using hL.dist_le_mul (x,0) hsx (x,y) hs
  have ha := root_product_bound hmon (norm_nonneg _) L.coe_nonneg hr
  rw [hdeg] at ha
  apply ha.trans
  change _ * ‖polynomialFamily c (x,0)‖ ≤ _
  have e : polynomialFamily c (x,0) = (P.unit (x,0))⁻¹ * D (x,0) := by
    rw [hpx,inv_mul_cancel_left₀ hnx]
  rw [e,norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hux.le (norm_nonneg _))
    (pow_nonneg L.coe_nonneg _)

/-- A local Łojasiewicz inequality for two holomorphic functions.
The zero-set inclusion is required only as a germ. -/
theorem zero_estimate {d g : V → ℂ} {p : V} (hd : AnalyticAt ℂ d p)
    (hg : AnalyticAt ℂ g p) (he : ∀ᶠ z in 𝓝 p, d z = 0 → g z = 0) :
    ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 ≤ K ∧ ∀ᶠ x in 𝓝 p, ‖g x‖^m ≤ K * ‖d x‖ := by
  by_cases h0 : d p = 0
  · by_cases hn : ∀ᶠ z in 𝓝 p, d z = 0
    · refine ⟨1,0,one_pos,le_rfl,?_⟩
      filter_upwards [he,hn] with z hz h using by simp [hz h]
    obtain ⟨v,hv⟩ := regular_line hd hn
    let F := fun z : V × ℂ => z.1 + p + z.2 • v
    have hF : AnalyticAt ℂ F 0 :=
      (analyticAt_fst.add analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
    have hFp : F 0 = p := by simp [F]
    have ht := hF.continuousAt.tendsto
    rw [hFp] at ht
    obtain ⟨m,K,hm,hK,h⟩ := vertical_estimate (D := d ∘ F) (G := g ∘ F)
      (hd.comp_of_eq hF hFp) (by simp [hFp,h0]) (by simpa [F] using hv) (hg.comp_of_eq hF hFp)
      (ht.eventually he)
    refine ⟨m,K,hm,hK,?_⟩
    filter_upwards [(FiniteMap.to_origin p).eventually h] with x hx
    simpa [F] using hx
  · let K := ‖g p / d p‖ + 1
    refine ⟨1,K,one_pos,by unfold K; positivity,?_⟩
    filter_upwards [(hg.div hd h0).continuousAt.norm.eventually_lt_const (lt_add_one _),
      hd.continuousAt.eventually_ne h0] with x hx hnx
    rw [pow_one,← div_le_iff₀ (norm_pos_iff.mpr hnx),← norm_div]
    exact hx.le

end Oka.Weak
