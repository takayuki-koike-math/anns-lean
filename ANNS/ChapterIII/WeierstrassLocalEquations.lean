module

public import ANNS.ChapterIII.WeierstrassDivision
public import ANNS.ChapterIII.RegularCoordinates
public import ANNS.ChapterI.RootContinuity

/-! # Local equations for a hypersurface and finitely many tests on it

Use preparation in one variable and divide the tests by the original
function. The leading coefficient is fixed to one in the root model.
All comparisons hold on a common neighborhood of the origin.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Filter Polynomial ANNS.RootContinuity Oka.HolGerm
open scoped Topology Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open Weierstrass

variable {V I : Type} {n : ℕ}

/-- Compare the two public conventions for the coefficient list. -/
theorem monic_family (c : V → ℕ → ℂ) (y : V) (h : c y n = 1) :
    Oka.coefficientPolynomial c (n+1) y =
      (coefficientPolynomial (fun j : Fin n => c y j.val)).val := by
  rw [← Oka.finiteCoefficientPolynomial_complex]
  obtain ⟨hm,hd⟩ := Oka.finiteCoefficientPolynomial_monic_degree (c y) n h
  let p := Polynomial.MonicDegreeEq.mk _ hm hd
  refine congrArg Subtype.val (monic_eq_of_lower_coeff p _ ?_)
  intro j
  rw [coefficientPolynomial_coeff]
  change (Oka.finiteCoefficientPolynomial (c y) (n+1)).coeff j.val = c y j.val
  rw [Oka.finiteCoefficientPolynomial_coeff,ite_eq_left (Nat.lt_succ_of_lt j.isLt)]

variable [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {f r : V × ℂ → ℂ} {g : I → V × ℂ → ℂ}

theorem prepared_equation (hf : AnalyticAt ℂ f 0)
    (hn : analyticOrderAt (fun w : ℂ => f (0,w)) 0 = n) :
    ∃ a : V → Fin n → ℂ, (∀ j, AnalyticAt ℂ (fun y => a y j) 0) ∧ a 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : V × ℂ), f x = 0 ↔ (coefficientPolynomial (a x.1)).val.eval x.2 = 0 := by
  obtain ⟨⟨u,P⟩,⟨hu,hp,he⟩,_⟩ := theorem_1_29 ((regular_ofFun_iff hf n).mpr hn)
  dsimp only at hu hp he
  let c := coefficientFunction P
  have ht : P.coeff n = 1 := hp.natDegree ▸ hp.monic.coeff_natDegree
  have htop : ∀ᶠ y in 𝓝 (0 : V), c y n = 1 := by
    apply Germ.coe_eq.mp
    exact (P.coeff n).representative_germ.trans (congrArg Subtype.val ht)
  have hd : P.degree < ((n+1 : ℕ) : WithBot ℕ) :=
    hp.degree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hpoly : (polynomialFunction P (n+1) : Germ (𝓝 (0 : V × ℂ)) ℂ) = (polynomial P).val :=
    congrArg Subtype.val (polynomialFunction_germ P (n+1) hd)
  have hmul : f =ᶠ[𝓝 0] fun x => u.representative x * polynomialFunction P (n+1) x := by
    apply Germ.coe_eq.mp
    change _ = (u.representative : Germ (𝓝 (0 : V × ℂ)) ℂ) *
      (polynomialFunction P (n+1) : Germ (𝓝 (0 : V × ℂ)) ℂ)
    rw [u.representative_germ,hpoly]
    exact congrArg Subtype.val he
  have hunit : u.representative 0 ≠ 0 := by
    have h0 : u.representative 0 = value u := congrArg Germ.value u.representative_germ
    rw [h0]
    exact (isUnit_iff_value_ne_zero u).mp hu
  refine ⟨fun y j => c y j.val,fun j => (P.coeff j.val).representative_analytic,?_,?_⟩
  · funext j
    exact (congrArg Germ.value (P.coeff j.val).representative_germ).trans (hp.lower j.isLt)
  have hproj : Tendsto Prod.fst (𝓝 (0 : V × ℂ)) (𝓝 (0 : V)) := continuous_fst.continuousAt
  filter_upwards [hmul,u.representative_analytic.continuousAt.eventually_ne hunit,
    hproj.eventually htop] with x hx hu' ht'
  rw [hx,mul_eq_zero,or_iff_right hu']
  change (Oka.coefficientPolynomial c (n+1) x.1).eval x.2 = 0 ↔ _
  rw [monic_family c x.1 ht']

/-- The remainder recovers the full value of the test on the hypersurface. -/
theorem remainder_equation (hf : AnalyticAt ℂ f 0)
    (hn : analyticOrderAt (fun w : ℂ => f (0,w)) 0 = n) (hr : AnalyticAt ℂ r 0) :
    ∃ b : Fin n → V → ℂ, (∀ j, AnalyticAt ℂ (b j) 0) ∧
      ∀ᶠ x in 𝓝 (0 : V × ℂ), f x = 0 → r x = ∑ j : Fin n, b j x.1 * x.2 ^ j.val := by
  obtain ⟨⟨q,P⟩,⟨hd,he⟩,_⟩ := division ((regular_ofFun_iff hf n).mpr hn) (ofFun r hr)
  dsimp only at hd he
  have hpoly : (polynomialFunction P n : Germ (𝓝 (0 : V × ℂ)) ℂ) = (polynomial P).val :=
    congrArg Subtype.val (polynomialFunction_germ P n hd)
  have hdiv : r =ᶠ[𝓝 0] fun x => f x * q.representative x + polynomialFunction P n x := by
    apply Germ.coe_eq.mp
    change _ = (f : Germ (𝓝 (0 : V × ℂ)) ℂ) * (q.representative : Germ (𝓝 (0 : V × ℂ)) ℂ) +
      (polynomialFunction P n : Germ (𝓝 (0 : V × ℂ)) ℂ)
    rw [q.representative_germ,hpoly]
    exact congrArg Subtype.val he
  refine ⟨fun j => (P.coeff j.val).representative,fun j => (P.coeff j.val).representative_analytic,?_⟩
  filter_upwards [hdiv] with x hx
  intro hz
  rw [hx,hz,zero_mul,zero_add,polynomialFunction,Oka.coefficientPolynomial_eval_sum]
  exact (Fin.sum_univ_eq_sum_range (fun i => coefficientFunction P x.1 i * x.2 ^ i) n).symm

variable [Finite I]

/-- One neighborhood for the main equation and all the auxiliary zero tests.
Both the empty family and degree zero are allowed. -/
theorem local_equations (hf : AnalyticAt ℂ f 0)
    (hn : analyticOrderAt (fun w : ℂ => f (0,w)) 0 = n)
    (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (a : V → Fin n → ℂ) (b : I → Fin n → V → ℂ),
      (∀ j, AnalyticAt ℂ (fun y => a y j) 0) ∧ a 0 = 0 ∧
      (∀ i j, AnalyticAt ℂ (b i j) 0) ∧
      ∀ᶠ x in 𝓝 (0 : V × ℂ), (f x = 0 ↔ (coefficientPolynomial (a x.1)).val.eval x.2 = 0) ∧
        (f x = 0 → ∀ i, g i x = 0 ↔ ∑ j : Fin n, b i j x.1 * x.2 ^ j.val = 0) := by
  obtain ⟨a,ha,h0,he⟩ := prepared_equation hf hn
  choose b hb hr using fun i => remainder_equation hf hn (hg i)
  refine ⟨a,b,ha,h0,hb,?_⟩
  filter_upwards [he,Filter.eventually_all.mpr hr] with x hx h
  exact ⟨hx,fun hz i => by rw [h i hz]⟩

/-- A nonzero germ admits the same reduction after one linear change of coordinates. -/
theorem linear_equations (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ x in 𝓝 (0 : V × ℂ), f x = 0) (hg : ∀ i, AnalyticAt ℂ (g i) 0) :
    ∃ (L : (V × ℂ) ≃L[ℂ] (V × ℂ)) (n : ℕ)
      (a : V → Fin n → ℂ) (b : I → Fin n → V → ℂ),
      (∀ j, AnalyticAt ℂ (fun y => a y j) 0) ∧ a 0 = 0 ∧
      (∀ i j, AnalyticAt ℂ (b i j) 0) ∧
      ∀ᶠ x in 𝓝 (0 : V × ℂ), (f (L x) = 0 ↔ (coefficientPolynomial (a x.1)).val.eval x.2 = 0) ∧
        (f (L x) = 0 → ∀ i, g i (L x) = 0 ↔ ∑ j : Fin n, b i j x.1 * x.2 ^ j.val = 0) := by
  have hu : ofFun f hf ≠ 0 := fun h => hn (Germ.coe_eq.mp (congrArg Subtype.val h))
  obtain ⟨L,n,hL⟩ := lemma_1_30 hu
  have hf' : AnalyticAt ℂ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt 0) (map_zero L)
  exact ⟨L,n,local_equations (g := fun i => g i ∘ L) hf' ((regular_ofFun_iff hf' n).mp hL)
    (fun i => (hg i).comp_of_eq (L.analyticAt 0) (map_zero L))⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
