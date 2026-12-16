module

public import Oka.GoodPart
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! Convergent germs are integrally closed, by the removable singularity theorem. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open HolGerm Weak
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}

theorem poly_sum (P : R[X]) (r : R →+* A) (x : A) :
    P.eval₂ r x = ∑ i : Fin (P.natDegree + 1), r (P.coeff i.val) * x ^ i.val := by
  rw [eval₂_eq_sum_range,Fin.sum_univ_eq_sum_range (fun i => r (P.coeff i) * x ^ i)]

theorem germ_zero_iff {f : V → ℂ} (hf : AnalyticAt ℂ f 0) :
    ofFun f hf = 0 ↔ ∀ᶠ z in 𝓝 (0 : V), f z = 0 :=
  ⟨fun h => Germ.coe_eq.mp (congrArg Subtype.val h), fun h => Subtype.ext (Germ.coe_eq.mpr h)⟩

theorem coeff_lift {P : (HolGerm V)[X]} (hm : P.Monic) :
    ∃ (c : Fin (P.natDegree+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) 0),
      (∀ i, ofFun (c i) (hc i) = P.coeff i.val) ∧ ∀ x, c (Fin.last P.natDegree) x = 1 := by
  let c := fun i : Fin (P.natDegree+1) =>
    if i = Fin.last P.natDegree then (fun _ : V => (1 : ℂ)) else (P.coeff i.val).representative
  have hc (i) : AnalyticAt ℂ (c i) 0 := by
    unfold c
    split
    · exact analyticAt_const
    · exact representative_analytic _
  refine ⟨c,hc,?_,by simp [c]⟩
  intro i
  by_cases hi : i = Fin.last P.natDegree
  · subst i
    rw [Fin.val_last,hm.coeff_natDegree]
    apply Subtype.ext
    change ((c _ : V → ℂ) : Germ (𝓝 (0 : V)) ℂ) = 1
    simp [c]
    rfl
  · apply Subtype.ext
    change ((c i : V → ℂ) : Germ (𝓝 (0 : V)) ℂ) = _
    rw [show c i = (P.coeff i.val).representative from ite_eq_right hi]
    exact representative_germ _

theorem sum_ofFun {I : Type} [Fintype I] (f : I → V → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ofFun (fun z => ∑ i, f i z) (analytic_sum _ f (fun i _ => hf i)) =
      ∑ i, ofFun (f i) (hf i) := by
  simpa only [germAt_zero_center] using germAt_sum f 0 hf (analytic_sum _ _ (fun i _ => hf i))

theorem clear_poly {K : Type} [Field K] (r : R →+* K) (hr : Function.Injective r)
    {P : R[X]} {a b : R} (hb : r b ≠ 0) (he : P.eval₂ r (r a / r b) = 0) :
    ∑ i : Fin (P.natDegree+1), P.coeff i.val * a ^ i.val * b ^ (P.natDegree-i.val) = 0 := by
  apply hr
  rw [map_sum,map_zero,← zero_mul (r b ^ P.natDegree),← he,poly_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_pow,map_pow,pow_sub₀ _ hb (Nat.le_of_lt_succ i.isLt),div_pow,div_eq_mul_inv]
  ring

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem root_of_clear {c : Fin (n+1) → V → ℂ} {x : V} {a b : ℂ} (hb : b ≠ 0)
    (he : ∑ i, c i x * a ^ i.val * b ^ (n-i.val) = 0) :
    polynomialFamily c (x,a/b) = 0 := by
  rw [polynomialFamily_eq_sum]
  apply mul_right_cancel₀ (pow_ne_zero n hb)
  rw [zero_mul,← he,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_sub₀ _ hb (Nat.le_of_lt_succ i.isLt),div_pow,div_eq_mul_inv]
  dsimp only
  ring

theorem root_uniform {c : Fin (n+1) → V → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (ht : ∀ x, c (Fin.last n) x = 1) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 (0 : V), ∀ y, polynomialFamily c (x,y) = 0 → ‖y‖ ≤ K := by
  refine ⟨max 1 (∑ i : Fin n, (‖c i.castSucc 0‖ + 1)),?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i => (hc i).continuousAt.norm.eventually_lt_const
    (lt_add_one _))] with x hx y hy
  exact (root_bound ht x y hy).trans (max_le_max le_rfl (Finset.sum_le_sum fun i _ => (hx _).le))

theorem ofFun_rep (u : HolGerm V) : ofFun u.representative u.representative_analytic = u :=
  Subtype.ext u.representative_germ

theorem integrally_closed (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : IsIntegrallyClosed (HolGerm V) := by
  let K := FractionRing (HolGerm V)
  let r := algebraMap (HolGerm V) K
  rw [isIntegrallyClosed_iff K]
  intro x hx
  obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective (HolGerm V) x
  have hnv : r v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  have hv' : v ≠ 0 := fun e => hnv (by rw [e,map_zero])
  obtain ⟨P,hm,he⟩ := hx
  obtain ⟨c,hc,hg,ht⟩ := coeff_lift hm
  have hz := clear_poly r (IsFractionRing.injective _ _) hnv (P := P) (a := u) he
  let a := u.representative
  let b := v.representative
  have ha : AnalyticAt ℂ a 0 := representative_analytic _
  have hb : AnalyticAt ℂ b 0 := representative_analytic _
  let s := fun (i : Fin (P.natDegree+1)) (z : V) =>
    c i z * a z ^ i.val * b z ^ (P.natDegree - i.val)
  have hs (i) : AnalyticAt ℂ (s i) 0 := ((hc i).mul (ha.pow _)).mul (hb.pow _)
  have hsum : ∀ᶠ z in 𝓝 (0 : V), ∑ i, s i z = 0 := by
    rw [← germ_zero_iff (analytic_sum _ s (fun i _ => hs i)),sum_ofFun s hs,← hz]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hg,← ofFun_rep u,← ofFun_rep v]
    rfl
  obtain ⟨M,hM⟩ := root_uniform hc ht
  obtain ⟨F,hF,hFe⟩ := Extension.riemann (f := fun z => a z / b z) (M := M) hb (by
    filter_upwards [hsum,hM,ha.eventually_analyticAt,hb.eventually_analyticAt]
      with z hz hK ha' hb' hn
    exact ⟨ha'.div hb' hn,hK _ (root_of_clear hn hz)⟩)
  refine ⟨ofFun F hF,(eq_div_iff hnv).mpr ?_⟩
  rw [← map_mul]
  apply congrArg r
  apply mul_right_cancel₀ hv'
  rw [← ofFun_rep v,← ofFun_rep u]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change ∀ᶠ z in 𝓝 (0 : V), F z * b z * b z = a z * b z
  filter_upwards [hFe] with z he'
  by_cases h : b z = 0
  · simp [h]
  rw [he' h,div_mul_cancel₀ _ h]

end Oka.Third
