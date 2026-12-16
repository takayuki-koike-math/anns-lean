module

public import Oka.NumeratorFamily
public import Oka.Removable

/-! Common denominators for locally bounded holomorphic functions on the unramified locus of a reduced monic covering. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable {n : ℕ} {p : V} {c : Fin (n+1) → V → ℂ} {f : V × ℂ → ℂ}

/-- Values of f over the exceptional divisor are immaterial. No continuity or
agreement of the limiting values on distinct branches is imposed. -/
def BoundedOff (c : Fin (n+1) → V → ℂ) (d : V → ℂ) (f : V × ℂ → ℂ) (p : V) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 p, d x ≠ 0 →
    ∀ y, polynomialFamily c (x,y) = 0 → Regular (hypersurface c) f (x,y) ∧ ‖f (x,y)‖ ≤ M

/-- A neighbourhood of the whole central fibre, allowing arbitrary ramifications. -/
def WeakAt (c : Fin (n+1) → V → ℂ) (f : V × ℂ → ℂ) (p : V) :=
  BoundedOff c (branch c) f p

def vectorPoly (r : Fin n → V → ℂ) (x : V) := ofFn n (fun i => r i x)

omit [FiniteDimensional ℂ V] in
theorem vector_analytic (r : Fin n → V → ℂ) (hr : ∀ i, AnalyticAt ℂ (r i) p) (y : ℂ) :
    AnalyticAt ℂ (fun z : V × ℂ => (vectorPoly r z.1).eval z.2) (p,y) := by
  unfold vectorPoly
  simp only [ofFn_eq_sum_monomial, ← C_mul_X_pow_eq_monomial,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X]
  exact analytic_sum _ (fun i (z : V × ℂ) => r i z.1 * z.2 ^ i.val)
    (fun i _ => ((hr i).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _))

/-- The derivative times any weak function has a holomorphic polynomial
representative of degree strictly less than n on the complement of d=0. -/
theorem derivative_denominator (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p)
    {d : V → ℂ} (hd : AnalyticAt ℂ d p)
    (hs : ∀ᶠ x in 𝓝 p, d x ≠ 0 → branch c x ≠ 0) (hf : BoundedOff c d f p) :
    ∃ r : Fin n → V → ℂ, (∀ i, AnalyticAt ℂ (r i) p) ∧
      ∀ᶠ x in 𝓝 p, d x ≠ 0 → ∀ y, polynomialFamily c (x,y) = 0 →
        (vectorPoly r x).eval y = vertical c (x,y) * f (x,y) := by
  obtain ⟨M,hm,hf⟩ := hf
  have hR (i : Fin n) : ∃ F : V → ℂ, AnalyticAt ℂ F p ∧
      ∀ᶠ x in 𝓝 p, d x ≠ 0 → F x = (interpolant c f x).coeff i.val := by
    obtain ⟨L,hL⟩ := interpolant_bound ht hc M hm i.val
    apply Extension.riemann (M := L) hd
    filter_upwards [hL,hs,hf,Filter.eventually_all.mpr
      (fun j => (hc j).eventually_analyticAt)] with x hx hsep hfx hcx hdx
    exact ⟨interpolant_analytic hn ht hcx (hsep hdx) (fun y hy => (hfx hdx y hy).1) _,
      hx f (fun y hy => (hfx hdx y hy).2)⟩
  choose r hr hre using hR
  refine ⟨r,hr,?_⟩
  filter_upwards [Filter.eventually_all.mpr hre] with x hx hdx y hy
  obtain ⟨hm,hm'⟩ := family_monic ht x
  have he : vectorPoly r x = interpolant c f x := by
    ext j
    unfold vectorPoly
    by_cases hj : j < n
    · rw [ofFn_coeff_eq_val_of_lt _ hj]
      exact hx ⟨j,hj⟩ hdx
    · have hh : (interpolant c f x).natDegree ≤ n-1 := by
        unfold interpolant
        simpa only [hm'] using numerator_degree (family c x) (fun y => f (x,y))
      rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hj),coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [he]
  exact numerator_eval hm.ne_zero (fun y => f (x,y)) hy

/-- A single denominator, the resultant, works for every such function.
The multiplier Q is independent of f, and only n holomorphic coefficients depend on f. -/
theorem common_denominator (hn : 0 < n)
    (ht : ∀ x, c (Fin.last n) x = 1) (hc : ∀ i, AnalyticAt ℂ (c i) p) :
    AnalyticAt ℂ (branch c) p ∧
    ∃ Q : V × ℂ → ℂ, (∀ y, AnalyticAt ℂ Q (p,y)) ∧
      ∀ f : V × ℂ → ℂ, WeakAt c f p →
        ∃ r : Fin n → V → ℂ, (∀ i, AnalyticAt ℂ (r i) p) ∧
        ∀ᶠ x in 𝓝 p, branch c x ≠ 0 → ∀ y, polynomialFamily c (x,y) = 0 →
          Q (x,y) * (vectorPoly r x).eval y = branch c x * f (x,y) := by
  obtain ⟨Q,hQ⟩ := bezout hn hc
  refine ⟨branch_analytic hc,fun z => (Q.map (atPoint p z.1)).eval z.2,
    mapped_analytic Q,fun f hf => ?_⟩
  obtain ⟨r,hr,he⟩ := derivative_denominator hn ht hc (branch_analytic hc)
    (Eventually.of_forall fun _ => id) hf
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx hb y hy
  rw [hx hb y hy,← hQ x y hy]
  ring

omit [FiniteDimensional ℂ V] in
/-- The common denominator is a nonzero germ when the general fibre is simple. -/
theorem common_denominator_nonzero (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) p)
    (hs : ∃ᶠ x in 𝓝 p, (family c x).Separable) :
    germAt (branch c) p (branch_analytic hc) ≠ 0 := by
  intro hz
  have he : ∀ᶠ x in 𝓝 p, branch c x = 0 :=
    (germAt_eq_iff (branch_analytic hc) (show AnalyticAt ℂ (fun _ => (0 : ℂ)) p
      from analyticAt_const)).mp hz
  exact hs (he.mono (fun x hx hsep => (branch_ne ht x).mpr hsep hx))

end Oka.Weak
