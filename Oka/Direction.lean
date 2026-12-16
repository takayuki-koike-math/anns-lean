module

public import Oka.CoefficientMatrix
public import Oka.Transport

@[expose] public section
/-! Choose a regular direction for every nonzero member of a finite family at once.
Prepare in that direction and extend all coefficient vectors to a common length. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open scoped Classical

/-- A shear and rescaling sending the final coordinate axis to the line through (a,b). -/
def triangularCoordinates (a : V) (b : ℂ) (hb : b ≠ 0) : (V × ℂ) ≃L[ℂ] (V × ℂ) where
  toFun z := (z.1 + z.2 • a, b * z.2)
  invFun z := (z.1 - (z.2 / b) • a, z.2 / b)
  left_inv z := by simp [hb]
  right_inv z := by
    have he : b * (z.2 / b) = z.2 := by rw [mul_comm, div_mul_cancel₀ _ hb]
    simp [he]
  map_add' z w := by simp [add_smul, mul_add, add_add_add_comm]
  map_smul' c z := by simp [smul_add, mul_smul, mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_regular_direction {Ω : Set (V × ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : V × ℂ) ∈ Ω) (s : V × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : V × ℂ), s z = 0) :
    ∃ L : (V × ℂ) ≃L[ℂ] (V × ℂ),
      ¬ ∀ᶠ w in 𝓝 (0 : ℂ), s (L (0, w)) = 0 := by
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds h0)
  obtain ⟨v, hv, hsv⟩ : ∃ v ∈ ball (0 : V × ℂ) (δ / 2), s v ≠ 0 := by
    by_contra! h
    exact hn (Filter.mem_of_superset (ball_mem_nhds _ (half_pos hδ)) h)
  -- Perturb only the last coordinate, so a single shear suffices in every dimension.
  obtain ⟨v, hv, hsv, hb⟩ : ∃ v ∈ ball (0 : V × ℂ) (δ / 2), s v ≠ 0 ∧ v.2 ≠ 0 := by
    by_cases hb : v.2 = 0
    · have hvΩ : v ∈ Ω := hδΩ (ball_subset_ball (half_lt_self hδ).le hv)
      have he : ∀ᶠ w in 𝓝 v, w ∈ ball (0 : V × ℂ) (δ / 2) ∧ s w ≠ 0 :=
        Filter.Eventually.and (isOpen_ball.mem_nhds hv) ((hs v hvΩ).continuousAt.eventually_ne hsv)
      have ht : Tendsto (fun y : ℂ => (v.1, y)) (𝓝[≠] (0 : ℂ)) (𝓝 v) := by
        rw [← hb]
        exact (continuous_const.prodMk continuous_id).continuousWithinAt
      obtain ⟨y, ⟨hy, hn⟩, hne⟩ := ((ht.eventually he).and
        (show ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ≠ 0 from self_mem_nhdsWithin)).exists
      exact ⟨_, hy, hn, hne⟩
    · exact ⟨v, hv, hsv, hb⟩
  let g : ℂ → ℂ := fun w => s (w • v)
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 2) := by
    apply hs.comp (analyticOnNhd_id.smul analyticOnNhd_const)
    intro w hw
    apply hδΩ
    rw [mem_ball, dist_zero_right, norm_smul]
    have hw' : ‖w‖ < 2 := mem_ball_zero_iff.mp hw
    have hv' : ‖v‖ < δ / 2 := mem_ball_zero_iff.mp hv
    calc
      ‖w‖ * ‖v‖ ≤ ‖w‖ * (δ / 2) := mul_le_mul_of_nonneg_left hv'.le (norm_nonneg _)
      _ < 2 * (δ / 2) := mul_lt_mul_of_pos_right hw' (half_pos hδ)
      _ = δ := by ring
  have hng : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    intro hz
    have he := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) hz
    have h1 : (1 : ℂ) ∈ ball 0 2 := by simp
    have hh := he h1
    exact hsv (by simpa [g] using hh)
  let L := triangularCoordinates v.1 v.2 hb
  have hL (w : ℂ) : L (0, w) = w • v := by ext <;> simp [L, triangularCoordinates, mul_comm]
  refine ⟨L, ?_⟩
  simpa only [hL] using hng

theorem regular_direction_of_nonzero_germ (a : (HolGerm (V × ℂ))) (ha : a ≠ 0) :
    ∃ L : (V × ℂ) ≃L[ℂ] (V × ℂ),
      ¬ ∀ᶠ y in 𝓝 (0 : ℂ), a.representative (L (0, y)) = 0 := by
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.mp a.representative_analytic.eventually_analyticAt
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : V × ℂ), a.representative z = 0 := by
    intro hz
    apply ha
    apply Subtype.ext
    rw [← a.representative_germ]
    exact Germ.coe_eq.mpr hz
  exact exists_regular_direction isOpen_ball (mem_ball_self hδ) a.representative hs hn

theorem simultaneous_regular_direction {ι : Type} [Fintype ι]
    (f : ι → V × ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ∃ L : (V × ℂ) ≃L[ℂ] (V × ℂ), ∀ i,
      HolGerm.ofFun (f i) (hf i) ≠ 0 →
      ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f i (L (0, y)) = 0 := by
  let a (i : ι) := HolGerm.ofFun (f i) (hf i)
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  let F := ∏ i ∈ s, a i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨L, hL⟩ := regular_direction_of_nonzero_germ F hF
  refine ⟨L, ?_⟩
  intro i hi hz
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hd : a i ∣ F := Finset.dvd_prod_of_mem a his
  obtain ⟨b, hb⟩ := hd
  have he : ∀ᶠ z in 𝓝 (0 : V × ℂ), F.representative z = f i z * b.representative z := by
    apply Germ.coe_eq.mp
    change (F.representative : Germ (𝓝 (0 : V × ℂ)) ℂ) =
      (f i : Germ (𝓝 (0 : V × ℂ)) ℂ) * (b.representative : Germ (𝓝 (0 : V × ℂ)) ℂ)
    rw [F.representative_germ, b.representative_germ]
    exact congrArg Subtype.val hb
  have ht : Tendsto (fun y : ℂ => L (0, y)) (𝓝 0) (𝓝 (0 : V × ℂ)) :=
    (HolGerm.linear_tendsto_zero L).comp
      (show Tendsto (fun y : ℂ => ((0 : V), y)) (𝓝 0) (𝓝 (0 : V × ℂ)) from
        (continuous_const.prodMk continuous_id).continuousAt)
  apply hL
  filter_upwards [ht.eventually he, hz] with y hy hfy
  simpa only [hfy, zero_mul] using hy

structure AnalyticUnitPolynomialFactor (f : V × ℂ → ℂ) where
  degree : ℕ
  coefficient : Fin (degree + 1) → V → ℂ
  coefficient_analytic : ∀ k, AnalyticAt ℂ (coefficient k) 0
  unit : V × ℂ → ℂ
  unit_analytic : AnalyticAt ℂ unit 0
  unit_nonzero : unit 0 ≠ 0
  factorization : ∀ᶠ z in 𝓝 (0 : V × ℂ), f z = unit z * polynomialFamily coefficient z
  monic_or_zero : (∀ x, coefficient (Fin.last degree) x = 1) ∨
    (degree = 0 ∧ ∀ k x, coefficient k x = 0)

theorem factor_of_germPreparation {f : V × ℂ → ℂ} (P : Preparation.GermPreparation f) :
    Nonempty (AnalyticUnitPolynomialFactor f) := by
  have he (z : V × ℂ) : polynomialFamily (fun k : Fin (P.degree + 1) => fun x => P.coefficient x k) z =
      (coefficientPolynomial P.coefficient (P.degree + 1) z.1).eval z.2 := by
    rw [polynomialFamily_eq_sum, coefficientPolynomial_eval_sum, Finset.sum_range]
  exact ⟨{
    degree := P.degree
    coefficient := fun k x => P.coefficient x k
    coefficient_analytic := fun k => P.coefficient_analytic k
    unit := P.unit
    unit_analytic := P.unit_analytic
    unit_nonzero := P.unit_nonzero
    factorization := by simpa only [he] using P.factorization
    monic_or_zero := Or.inl P.leading_one }⟩

theorem factor_of_zero_germ (f : V × ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hz : HolGerm.ofFun f hf = 0) : Nonempty (AnalyticUnitPolynomialFactor f) := by
  have he : ∀ᶠ z in 𝓝 (0 : V × ℂ), f z = 0 := Germ.coe_eq.mp (congrArg Subtype.val hz)
  refine ⟨{
    degree := 0
    coefficient := fun _ _ => 0
    coefficient_analytic := fun _ => analyticAt_const
    unit := fun _ => 1
    unit_analytic := analyticAt_const
    unit_nonzero := one_ne_zero
    factorization := ?_
    monic_or_zero := Or.inr ⟨rfl, fun _ _ => rfl⟩ }⟩
  simpa only [polynomialFamily_eq_sum, zero_mul, Finset.sum_const_zero, mul_zero] using he

theorem finite_preparation [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] (f : ι → V × ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ∃ L : (V × ℂ) ≃L[ℂ] (V × ℂ), ∀ i,
      Nonempty (AnalyticUnitPolynomialFactor (fun z => f i (L z))) := by
  obtain ⟨L, hL⟩ := simultaneous_regular_direction f hf
  refine ⟨L, ?_⟩
  intro i
  have hfi : AnalyticAt ℂ (fun z => f i (L z)) 0 :=
    (hf i).comp_of_eq (L.analyticAt 0) (map_zero L)
  by_cases hi : HolGerm.ofFun (f i) (hf i) = 0
  · apply factor_of_zero_germ _ hfi
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have he : ∀ᶠ z in 𝓝 (0 : V × ℂ), f i z = 0 := Germ.coe_eq.mp (congrArg Subtype.val hi)
    exact (HolGerm.linear_tendsto_zero L).eventually he
  · obtain ⟨P⟩ := Preparation.exists_germPreparation
      (fun z => f i (L z)) hfi (hL i hi)
    exact factor_of_germPreparation P

def paddedCoefficient {d : ℕ} (c : Fin (d + 1) → V → ℂ) (N : ℕ)
    (k : Fin (N + 1)) (x : V) : ℂ := if hk : k.val < d + 1 then c ⟨k, hk⟩ x else 0

theorem paddedCoefficient_analytic {d : ℕ} (c : Fin (d + 1) → V → ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) 0) (N : ℕ) (k : Fin (N + 1)) :
    AnalyticAt ℂ (paddedCoefficient c N k) 0 := by
  by_cases hk : k.val < d + 1
  · have he : paddedCoefficient c N k = c ⟨k.val, hk⟩ := by
      funext x; simp only [paddedCoefficient, dite_eq_left hk]
    rw [he]
    exact hc _
  · have he : paddedCoefficient c N k = (fun _ => 0) := by
      funext x; simp only [paddedCoefficient, dite_eq_right hk]
    rw [he]
    exact analyticAt_const

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem polynomialFamily_pad {d : ℕ} (c : Fin (d + 1) → V → ℂ) (N : ℕ) (hdN : d ≤ N)
    (z : V × ℂ) : polynomialFamily (paddedCoefficient c N) z = polynomialFamily c z := by
  apply congrArg (Polynomial.eval z.2)
  ext k
  by_cases hk : k < d + 1
  · have hkN : k < N + 1 := by omega
    rw [ofFn_coeff_eq_val_of_lt _ hkN, ofFn_coeff_eq_val_of_lt _ hk]
    simp only [paddedCoefficient, dite_eq_left hk]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    by_cases hkN : k < N + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hkN]
      simp only [paddedCoefficient, dite_eq_right hk]
    · exact ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hkN)

end Oka
