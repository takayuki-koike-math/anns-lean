module

public import Oka.SquareFreePart
public import Oka.LocalEquation

/-! On a generically simple monic hypersurface, vanishing implies analytic divisibility. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open HolGerm Second FiniteMap Third Weak
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


theorem scalar_dvd {P Q : ℂ[X]} (hm : P.Monic) (hs : P.Separable)
    (hd : Q.natDegree ≤ P.natDegree) (h : ∀ y, P.eval y = 0 → Q.eval y = 0) :
    Q = P * C (Q.coeff P.natDegree) := by
  by_cases hz : Q = 0
  · simp [hz]
  have hdvd : P ∣ Q := by
    apply (IsAlgClosed.splits P).dvd_of_roots_le_roots hm.ne_zero
    apply (Multiset.le_iff_subset (nodup_roots hs)).mpr
    exact fun y hy => (mem_roots hz).mpr (h _ ((mem_roots hm.ne_zero).mp hy))
  obtain ⟨R,rfl⟩ := hdvd
  rw [natDegree_mul hm.ne_zero (right_ne_zero_of_mul hz)] at hd
  have he := eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by omega)
  rw [he,coeff_mul_C,hm.coeff_natDegree,one_mul]

variable {n : ℕ} {c : Fin (n+1) → V → ℂ}

theorem family_zero_germ (hc : ∀ i, AnalyticAt ℂ (c i) 0) :
    germAt (polynomialFamily c) 0 (polynomialFamily_analytic c 0 hc) =
      polynomial ((form c hc).map origin) := by
  have h : polynomialAt (constantCoefficient (V := V) 0) = polynomial := by
    apply Polynomial.ringHom_ext
    · intro a
      exact polynomialAt_C _ _
    · rw [polynomialAt_X,show constantCoefficient (V := V) 0 = 0 from rfl,
        map_zero,map_zero,add_zero]
  rw [germAt_polynomialFamily]
  change polynomialAt (constantCoefficient (V := V) 0)
    (ofFn (n+1) (fun i => germAt (c i) 0 (hc i))) = _
  rw [h]
  apply congrArg polynomial
  ext i
  rw [coeff_map,form]
  by_cases hi : i < n+1
  · rw [ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi,germAt_zero_center]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
      ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),map_zero]

theorem remainder_eq (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (ht : ∀ x, c (Fin.last n) x = 1) (hn : ofFun (branch c) (branch_analytic hc) ≠ 0)
    {r : Fin (n+1) → V → ℂ} (hr : ∀ i, AnalyticAt ℂ (r i) 0)
    (hv : ∀ᶠ x in 𝓝 (0:V), ∀ y, polynomialFamily c (x,y) = 0 → polynomialFamily r (x,y) = 0) :
    ∀ᶠ z in 𝓝 (0 : V × ℂ), polynomialFamily r z =
      polynomialFamily c z * r (Fin.last n) z.1 := by
  let a := fun z : V × ℂ => branch c z.1
  let b := fun z : V × ℂ => polynomialFamily c z * r (Fin.last n) z.1
  have ha : AnalyticAt ℂ a 0 := (branch_analytic hc).comp_of_eq (f := Prod.fst) analyticAt_fst rfl
  have hb : AnalyticAt ℂ b 0 := (polynomialFamily_analytic c 0 hc).mul
    ((hr _).comp_of_eq (f := Prod.fst) analyticAt_fst rfl)
  have ha' : germAt a 0 ha ≠ 0 := by
    rw [germAt_zero_center,ne_eq,germ_zero_iff]
    intro h
    apply hn
    rw [germ_zero_iff]
    exact (continuous_id.prodMk (continuous_const (y := (0:ℂ)))).continuousAt.tendsto.eventually h
  apply (germAt_eq_iff (polynomialFamily_analytic r 0 hr) hb).mp
  apply mul_left_cancel₀ ha'
  apply germAt_congr (ha.mul (polynomialFamily_analytic r 0 hr)) (ha.mul hb)
  filter_upwards [(continuous_fst (Y := ℂ)).continuousAt.tendsto.eventually hv] with z hz
  by_cases h : branch c z.1 = 0
  · simp [a,h]
  have hi := (family_monic ht z.1).2
  have hd : (family r z.1).natDegree ≤ (family c z.1).natDegree := by
    rw [hi]
    exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  have he := scalar_dvd (family_monic ht z.1).1 ((branch_ne ht _).mp h) hd hz
  change a z * (family r z.1).eval z.2 =
    a z * ((family c z.1).eval z.2 * r (Fin.last n) z.1)
  rw [he,eval_mul,eval_C,hi]
  simp only [family,word,ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self n)]
  rfl

theorem family_division [FiniteDimensional ℂ V] (hc : ∀ i, AnalyticAt ℂ (c i) 0)
    (ht : ∀ x, c (Fin.last n) x = 1) (hn : ofFun (branch c) (branch_analytic hc) ≠ 0)
    {f : V × ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hv : ∀ᶠ z in 𝓝 (0 : V × ℂ), polynomialFamily c z = 0 → f z = 0) :
    Divides (polynomialFamily c) f 0 := by
  obtain ⟨r,u,t,hr,hu,ht',hv',he⟩ :=
    lift_vanishing (q := (0 : V × ℂ)) {z | polynomialFamily c z = 0}
      c hc ht (fun _ h => h) f hf hv
  have h := remainder_eq hc ht hn hr hv'
  refine ⟨fun z => u z * r (Fin.last n) z.1 + t z,
    (hu.mul ((hr _).comp_of_eq (f := Prod.fst) analyticAt_fst rfl)).add ht',?_⟩
  filter_upwards [he,h] with z h1 h2
  rw [h1,h2]
  ring

end Oka.Cartan
