module

public import Oka.SmoothExtension
public import Oka.UniformWeak

/-! Every simple point of the monic model is a holomorphic retract. Every root lifts over a full base neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

open HolGerm Weak
variable {n : ℕ} {q : V × ℂ} {c : Fin (n+1) → V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem model_center (q : V × ℂ) (D : (HolGerm V)[X])
    (h0 : D.map HolGerm.value = X ^ D.natDegree) :
    model q D q.1 = (X - C q.2) ^ D.natDegree := by
  apply Polynomial.funext
  intro y
  change onProd (model q D) (q.1,y) = _
  rw [model_value]
  dsimp only
  rw [show (q.1,y) - q = (0,y-q.2) by ext <;> simp,
    polynomialFunction_center D (D.natDegree + 1) (degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))), h0]
  simp

omit [FiniteDimensional ℂ V] in
theorem top_near (q : V × ℂ) (D : (HolGerm V)[X]) (hm : D.Monic) :
    ∀ᶠ x in 𝓝 q.1, coefficientFunction D (x-q.1) D.natDegree = 1 := by
  have ht : ∀ᶠ x in 𝓝 (0 : V), coefficientFunction D x D.natDegree = 1 := by
    apply Germ.coe_eq.mp
    exact (D.coeff D.natDegree).representative_germ.trans
      (congrArg Subtype.val (show D.coeff D.natDegree = 1 from hm))
  exact (to_origin q.1).eventually ht

theorem local_factor (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hq : q ∈ hypersurface c) :
    ∃ D H : (HolGerm V)[X], D.Monic ∧ D.map HolGerm.value = X ^ D.natDegree ∧
      0 < D.natDegree ∧ (∀ᶠ z in 𝓝 q, onProd (model q H) z ≠ 0) ∧
      ∀ᶠ x in 𝓝 q.1, family c x = model q D x * model q H x := by
  obtain ⟨D,H,hm,h0,hu,_,he⟩ := fibre_factor (q := q) hc ht
  have hE := extend_product (P := family c) (polynomialFamily_analytic _ q hc) D H he
  have hU : onProd (model q H) q ≠ 0 := by
    rw [← germAt_value _ q (model_analytic q H),model_germ]
    exact (isUnit_iff_value_ne_zero _).mp hu
  refine ⟨D,H,hm,h0,?_,(model_analytic q H).continuousAt.eventually_ne hU,hE⟩
  change (family c q.1).eval q.2 = 0 at hq
  unfold onProd at hU
  rw [hE.self_of_nhds,model_center q D h0,eval_mul,mul_eq_zero,or_iff_left hU] at hq
  exact Nat.pos_of_ne_zero fun hn => by simp [hn] at hq

theorem lift_root (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hq : q ∈ hypersurface c)
    {F : V × ℂ → Prop} (hF : ∀ᶠ z in 𝓝 q, F z) :
    ∀ᶠ x in 𝓝 q.1, ∃ y, (x,y) ∈ hypersurface c ∧ F (x,y) := by
  obtain ⟨D,H,hm,h0,hd,_,he⟩ := local_factor ht hc hq
  filter_upwards [he,top_near q D hm,roots_near q D hm h0 hF] with x hx hu hs
  have hdeg : (model q D x).natDegree = D.natDegree := by
    rw [model,natDegree_comp,natDegree_X_sub_C,mul_one,← finiteCoefficientPolynomial_complex]
    exact (finiteCoefficientPolynomial_monic_degree _ _ hu).2
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root (model q D x) (fun h =>
    hd.ne' (hdeg.symm.trans (Nat.eq_zero_of_le_zero (natDegree_le_iff_degree_le.mpr (by simpa using h.le)))))
  refine ⟨y,?_,hs y hy⟩
  change (family c x).eval y = 0
  rw [hx,eval_mul,show (model q D x).eval y = 0 from hy,zero_mul]

theorem simple_smooth (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hq : q ∈ hypersurface c)
    (hb : branch c q.1 ≠ 0) : q ∈ smooth (hypersurface c) := by
  obtain ⟨D,H,hm,h0,hd,hu,he⟩ := local_factor ht hc hq
  have hd1 : D.natDegree = 1 := by
    have hsep := (branch_ne ht q.1).mp hb
    rw [he.self_of_nhds,model_center q D h0] at hsep
    by_contra hn
    have hsq : ((X-C q.2)*(X-C q.2)).Separable := by
      rw [← pow_two]
      exact hsep.of_mul_left.of_dvd (pow_dvd_pow _ (by omega))
    exact not_isUnit_X_sub_C q.2 (hsq.isCoprime.isUnit_of_dvd (dvd_refl _))
  let b := fun x => coefficientFunction D (x-q.1) 0
  let F := fun z : V × ℂ => (z.1, q.2 - b z.1)
  have hba : AnalyticAt ℂ b q.1 :=
    (D.coeff 0).representative_analytic.comp_of_eq
      (analyticAt_id.sub analyticAt_const) (sub_self _)
  refine ⟨hq,F,analyticAt_fst.prod (analyticAt_const.sub (hba.comp_of_eq analyticAt_fst rfl)),?_⟩
  have hf : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  filter_upwards [hu,hf.eventually he,hf.eventually (top_near q D hm)] with z hz hze hzt
  rw [hd1] at hzt
  have eq (t : ℂ) : (model q D z.1).eval t = b z.1 + (t-q.2) := by
    simp [model,hd1,coefficientPolynomial,hzt,b]
  constructor
  · change (family c z.1).eval (q.2-b z.1) = 0
    rw [hze,eval_mul,eq,show b z.1 + (q.2-b z.1-q.2) = 0 by ring,zero_mul]
  · intro h
    change (family c z.1).eval z.2 = 0 at h
    change (model q H z.1).eval z.2 ≠ 0 at hz
    rw [hze,eval_mul,eq,mul_eq_zero,or_iff_left hz] at h
    refine Prod.ext rfl ?_
    change q.2 - b z.1 = z.2
    linear_combination -h

end Oka.Third
