module

public import Oka.RootControl

/-! Extend a vanishing germ to a polynomial on whole nearby fibres.
A unit at the original point annihilates the other branches. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


open HolGerm

def family {n : ℕ} (c : Fin (n+1) → V → ℂ) (x : V) := word n (fun i => c i x)

variable {n : ℕ} {q : V × ℂ}

theorem realize {p : (HolGerm V)[X]} (hp : p.natDegree ≤ n) (q : V × ℂ) :
    ∃ (c : Fin (n+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) q.1),
      germAt (polynomialFamily c) q (polynomialFamily_analytic c q hc) = polynomial p := by
  let b := constantCoefficient (V := V) q.2
  let e := algEquivAevalXAddC b
  let r := e.symm p
  have hr : r.natDegree ≤ n := by
    rw [← natDegree_translate b r]
    simpa only [r, e, AlgEquiv.apply_symm_apply] using hp
  choose c hc hce using fun i : Fin (n+1) =>
    exists_germAt_representative (r.coeff i.val) q.1
  have he : ofFn (n+1) (fun i => germAt (c i) q.1 (hc i)) = r := by
    ext i
    by_cases hi : i < n+1
    · rw [ofFn_coeff_eq_val_of_lt _ hi, hce]
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi),
        coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega)]
  refine ⟨c, hc, ?_⟩
  rw [germAt_polynomialFamily c q hc, he]
  exact congrArg polynomial (e.apply_symm_apply p)

theorem germ_prod (g h : V → ℂ) (p : V) (ha : AnalyticAt ℂ g p) (hb : AnalyticAt ℂ h p) :
    germAt (g * h) p (ha.mul hb) = germAt g p ha * germAt h p hb := rfl

theorem extend_product {P : V → ℂ[X]} (ha : AnalyticAt ℂ (onProd P) q)
    (D H : (HolGerm V)[X]) (h : germAt (onProd P) q ha = polynomial (D * H)) :
    ∀ᶠ x in 𝓝 q.1, P x = model q D x * model q H x := by
  have he : onProd P =ᶠ[𝓝 q] (fun z => onProd (model q D) z * onProd (model q H) z) := by
    apply (germAt_eq_iff ha ((model_analytic q D).mul (model_analytic q H))).mp
    rw [germ_prod _ _ q (model_analytic q D) (model_analytic q H), model_germ, model_germ, h, map_mul]
  apply extend_fibre_eq (q := q)
  filter_upwards [he] with z hz
  simpa only [onProd, eval_mul] using hz

theorem fibre_factor {c : Fin (n+1) → V → ℂ} (hc : ∀ i, AnalyticAt ℂ (c i) q.1)
    (htop : ∀ x, c (Fin.last n) x = 1) [FiniteDimensional ℂ V] :
    ∃ D H : (HolGerm V)[X], D.Monic ∧ D.map HolGerm.value = X ^ D.natDegree ∧
      IsUnit (polynomial H) ∧ D.natDegree + H.natDegree = n ∧
      germAt (polynomialFamily c) q (polynomialFamily_analytic c q hc) = polynomial (D * H) := by
  let p := ofFn (n+1) (fun i => germAt (c i) q.1 (hc i))
  have hp : p.natDegree ≤ n := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have h1 : p.coeff n = 1 := by
    unfold p
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)]
    change germAt (c (Fin.last n)) q.1 _ = 1
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun _ => htop _)
  have hm := monic_of_natDegree_le_of_coeff_eq_one n hp h1
  have hd : p.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hp (by rw [h1]; exact one_ne_zero)
  let b := constantCoefficient (V := V) q.2
  let e := algEquivAevalXAddC b
  obtain ⟨D, H, hD, hD0, _, hu, he, hdeg⟩ := monic_local_factor (e p) (hm.comp_X_add_C b)
  refine ⟨D, H, hD, hD0, hu, hdeg.trans ((natDegree_translate b p).trans hd), ?_⟩
  rw [germAt_polynomialFamily, ← he]
  rfl

/-- After multiplication by a unit, f is a polynomial of bounded degree modulo the pivot.
The polynomial vanishes on the whole specified fibre even if f is defined on just one branch. -/
theorem lift_vanishing [FiniteDimensional ℂ V] (Z : Set (V × ℂ))
    (c : Fin (n+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) q.1)
    (htop : ∀ x, c (Fin.last n) x = 1)
    (hz : ∀ z ∈ Z, polynomialFamily c z = 0)
    (f : V × ℂ → ℂ) (hf : AnalyticAt ℂ f q) (hv : ∀ᶠ z in 𝓝 q, z ∈ Z → f z = 0) :
    ∃ (r : Fin (n+1) → V → ℂ) (u t : V × ℂ → ℂ),
      (∀ i, AnalyticAt ℂ (r i) q.1) ∧ AnalyticAt ℂ u q ∧ AnalyticAt ℂ t q ∧
      (∀ᶠ x in 𝓝 q.1, ∀ y, (x,y) ∈ Z → polynomialFamily r (x,y) = 0) ∧
      ∀ᶠ z in 𝓝 q, f z = u z * polynomialFamily r z + t z * polynomialFamily c z := by
  obtain ⟨D, H, hD, hD0, hu, hdeg, hp⟩ := fibre_factor (q := q) hc htop
  obtain ⟨s, hs, a, he⟩ := distinguished_division D hD hD0 (germAt f q hf)
  have hs' : s.natDegree ≤ D.natDegree :=
    natDegree_le_iff_degree_le.mpr hs.le
  have hN := (natDegree_mul_le (p := s) (q := H)).trans
    ((Nat.add_le_add_right hs' H.natDegree).trans hdeg.le)
  obtain ⟨r, hr, hR⟩ := realize hN q
  obtain ⟨b, hb, hb'⟩ := exists_germAt_representative a q
  have hnear : f =ᶠ[𝓝 q] fun z => onProd (model q s) z + onProd (model q D) z * b z := by
    apply (germAt_eq_iff hf ((model_analytic q s).add ((model_analytic q D).mul hb))).mp
    have hadd (g h : V × ℂ → ℂ) (ha : AnalyticAt ℂ g q) (hb : AnalyticAt ℂ h q) :
        germAt (g + h) q (ha.add hb) = germAt g q ha + germAt h q hb := rfl
    rw [hadd _ _ (model_analytic q s) ((model_analytic q D).mul hb),
        germ_prod _ _ q (model_analytic q D) hb, model_germ, model_germ, hb', he]
  have hroots := roots_near q D hD hD0 (hnear.and hv)
  have hP := extend_product (P := family c) (polynomialFamily_analytic c q hc) D H hp
  have hS := extend_product (P := family r) (polynomialFamily_analytic r q hr) s H hR
  obtain ⟨w, hw⟩ := hu
  obtain ⟨u, hU, hU'⟩ :=
    exists_germAt_representative (↑(w⁻¹) : HolGerm (V × ℂ)) q
  refine ⟨r, u, fun z => b z * u z, hr, hU, hb.mul hU, ?_, ?_⟩
  · filter_upwards [hroots, hP, hS] with x hx hpx hsx y hxy
    have hz' : (family c x).eval y = 0 := hz _ hxy
    rw [hpx, eval_mul, mul_eq_zero] at hz'
    change (family r x).eval y = 0
    rw [hsx, eval_mul]
    rcases hz' with hd | hh
    · obtain ⟨hf', hv'⟩ := hx y hd
      change f (x,y) = (model q s x).eval y + (model q D x).eval y * b (x,y) at hf'
      rw [hd, zero_mul, add_zero, hv' hxy] at hf'
      rw [← hf', zero_mul]
    · rw [hh, mul_zero]
  · have hu' : ∀ᶠ z in 𝓝 q, u z * onProd (model q H) z = 1 := by
      apply (germAt_eq_iff (hU.mul (model_analytic q H))
        (show AnalyticAt ℂ (fun _ => (1 : ℂ)) q from analyticAt_const)).mp
      rw [germ_prod _ _ q hU (model_analytic q H), model_germ, hU', ← hw, Units.inv_mul]
      rfl
    have ht := (continuous_fst.continuousAt (x := q)).tendsto
    filter_upwards [ht.eventually hP, ht.eventually hS, hu', hnear] with z hpz hsz huz hez
    change f z = u z * (family r z.1).eval z.2 + b z * u z * (family c z.1).eval z.2
    rw [hez, hsz, hpz, eval_mul, eval_mul]
    unfold onProd at *
    linear_combination -((model q s z.1).eval z.2 + (model q D z.1).eval z.2 * b z) * huz

end Oka.Second
