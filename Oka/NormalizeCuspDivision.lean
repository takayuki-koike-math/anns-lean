module

public import Oka.Division

/-! Rearrange convergent germs by residue class of the exponent via Weierstrass division by Tⁿ − x. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial HolGerm


namespace Cuspidal

def powerPolynomial (n : ℕ) : (HolGerm ℂ)[X] :=
  X ^ n - C (ofFun id analyticAt_id)

theorem powerPolynomial_germ (n : ℕ) :
    polynomial (powerPolynomial n) = ofFun (fun z : ℂ × ℂ => z.2 ^ n - z.1)
      ((analyticAt_snd.pow n).sub analyticAt_fst) := by
  apply Subtype.ext
  change evalLast (powerPolynomial n) = _
  rw [powerPolynomial,map_sub,map_pow,evalLast,coe_eval₂RingHom,eval₂_X,eval₂_C]
  rfl

theorem power_expansion {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ a : ℕ → ℂ → ℂ, (∀ i, AnalyticAt ℂ (a i) 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f t = ∑ i ∈ Finset.range n, a i (t ^ n) * t ^ i := by
  have d : (powerPolynomial n).natDegree = n := natDegree_X_pow_sub_C _
  have m : (powerPolynomial n).Monic := monic_X_pow_sub_C _ hn
  have e : (powerPolynomial n).map value = X ^ (powerPolynomial n).natDegree := by
    rw [d,powerPolynomial,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,value_ofFun]
    simp
  let F : ℂ × ℂ → ℂ := fun z => f z.2
  have hF : AnalyticAt ℂ F 0 := hf.comp_of_eq analyticAt_snd rfl
  obtain ⟨r,hr,q,hq⟩ := distinguished_division _ m e (ofFun F hF)
  rw [d] at hr
  rw [← polynomialFunction_germ r n hr,powerPolynomial_germ,
    ← show ofFun _ q.representative_analytic = q from Subtype.ext q.representative_germ] at hq
  have t : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      F z = polynomialFunction r n z + (z.2 ^ n - z.1) * q.representative z :=
    Germ.coe_eq.mp (congrArg Subtype.val hq)
  have c : Tendsto (fun t : ℂ => (t ^ n,t)) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.pow_apply,id_eq,zero_pow hn] using!
      ((continuous_id.pow n).prodMk continuous_id).tendsto (0 : ℂ)
  refine ⟨fun i => (r.coeff i).representative,fun i => (r.coeff i).representative_analytic,?_⟩
  filter_upwards [c.eventually t] with z hz
  simpa only [F,polynomialFunction,coefficientPolynomial_eval_sum,
    coefficientFunction,sub_self,zero_mul,add_zero] using hz

theorem even_odd {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f t = a (t ^ 2) + b (t ^ 2) * t := by
  obtain ⟨a,ha,h⟩ := power_expansion hf (n := 2) (by decide)
  exact ⟨a 0,a 1,ha _,ha _,h.mono fun t ht => by simpa [Finset.sum_range_succ] using ht⟩

end Cuspidal
end Oka.Grauert.Normalize
