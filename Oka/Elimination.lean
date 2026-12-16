module

public import Oka.RootTests

/-! Eliminate the last variable by descending degree. On the closed locus where
all remainders vanish the pivot alone describes the fibre. On every other piece
a nonzero remainder of smaller degree is a new pivot. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Linear tests on common roots of an arbitrary finite system of univariate polynomials.
The extra inequality is absorbed by multiplication in the fixed degree case. -/
theorem eliminate_tests (n d : ℕ)
    {ι : Type} [Fintype ι] {Z : Set V} (hZ : AnalyticSetAt Z 0)
    {a : V → ℂ} (ha : AnalyticAt ℂ a 0)
    {P : V → ℂ[X]} (hP : AP P) (Q : ι → V → ℂ[X]) (hQ : ∀ i, AP (Q i))
    (hd : ∀ x ∈ Z, a x ≠ 0 → P x ≠ 0 ∧ (P x).natDegree ≤ d) :
    Tests (0 : V) (fun x v => x ∈ Z → a x ≠ 0 → ∀ y : ℂ,
      (P x).eval y = 0 → (∀ i, (Q i x).eval y = 0) → (word n v).eval y = 0) := by
  induction d generalizing ι Z a P with
  | zero =>
    apply (Tests.trivial (I := Fin (n+1)) (p := (0 : V))).congr
    intro x v
    refine ⟨fun _ hx hax y hy _ => ?_, fun _ => trivial⟩
    obtain ⟨hn, hdeg⟩ := hd x hx hax
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [he, eval_C] at hy
    exact (hn (he.trans (by rw [hy, map_zero]))).elim
  | succ d ih =>
    let u (x : V) := (P x).coeff (d+1)
    have hu : AnalyticAt ℂ u 0 := hP.analytic _
    have hlo := ih (hZ.cut hu) ha hP Q hQ (by
      rintro x ⟨hx, hux⟩ hax
      obtain ⟨hn, hdeg⟩ := hd x hx hax
      refine ⟨hn, ?_⟩
      by_contra! he
      have htop : (P x).natDegree = d+1 := by omega
      apply (leadingCoeff_ne_zero.mpr hn)
      rw [leadingCoeff, htop]
      exact hux)
    let b := fun x => a x * u x
    have hb : AnalyticAt ℂ b 0 := ha.mul hu
    have high (x) (hx : x ∈ Z) (hbx : b x ≠ 0) : (P x).natDegree = d+1 :=
      natDegree_eq_of_le_of_coeff_ne_zero (hd x hx (left_ne_zero_of_mul hbx)).2
        (right_ne_zero_of_mul hbx)
    choose k hk using fun i => (hQ i).bound
    let R (i : ι) (x : V) := prem d (k i) (P x) (Q i x)
    have hR (i) : AP (R i) := hP.prem (hQ i) d (k i)
    have hdeg (x) (hx : x ∈ Z) (hbx : b x ≠ 0) (i) : (R i x).natDegree ≤ d :=
      prem_bound (high x hx hbx).le ((hk i x).trans (Nat.le_add_left _ _))
    let c (j : ι × Fin (d+1)) (x : V) := (R j.1 x).coeff j.2.val
    have hc (j) : AnalyticAt ℂ (c j) 0 := (hR j.1).analytic _
    have hsame := fixed_tests (hZ.cuts c hc) hb hP
      (fun x hx hbx => high x hx.1 hbx) n
    let S : Option ι → V → ℂ[X] := fun i => Option.elim i P Q
    have hS (i) : AP (S i) := by
      cases i with
      | none => exact hP
      | some j => exact hQ j
    have hmore := Tests.all _ (fun j : ι × Fin (d+1) =>
      ih hZ (hb.mul (hc j)) (hR j.1) S hS (by
        intro x hx hh
        refine ⟨?_, hdeg x hx (left_ne_zero_of_mul hh) _⟩
        intro e
        exact right_ne_zero_of_mul hh (by simp [c, e])))
    apply (hlo.and (hsame.and hmore)).congr
    intro x v
    constructor
    · rintro ⟨lo, same, more⟩ hx hax y hy hyQ
      by_cases hux : u x = 0
      · exact lo ⟨hx, hux⟩ hax y hy hyQ
      have hbx : b x ≠ 0 := mul_ne_zero hax hux
      by_cases hcx : ∀ j, c j x = 0
      · exact same ⟨hx, hcx⟩ hbx y hy
      obtain ⟨j, hj⟩ := not_forall.mp hcx
      apply more j hx (mul_ne_zero hbx hj) y
      · exact (prem_eval_zero_iff hux hy (k j.1) (Q j.1 x)).mpr (hyQ j.1)
      · rintro (_ | i)
        · exact hy
        · exact hyQ i
    · intro h
      refine ⟨fun hx => h hx.1, ?_, ?_⟩
      · rintro ⟨hx, hcx⟩ hbx y hy
        apply h hx (left_ne_zero_of_mul hbx) y hy
        intro i
        apply (prem_eval_zero_iff (show (P x).coeff (d+1) ≠ 0 from right_ne_zero_of_mul hbx)
          hy (k i) (Q i x)).mp
        have hr := (poly_zero (hdeg x hx hbx i)).mpr (fun l => hcx (i,l))
        change (R i x).eval y = 0
        rw [hr, eval_zero]
      · intro j hx hh y _ hS'
        have hbx : b x ≠ 0 := left_ne_zero_of_mul hh
        exact h hx (left_ne_zero_of_mul hbx) y (hS' none) (fun i => hS' (some i))

variable [FiniteDimensional ℂ V]

theorem fibre_tests (ind : OkaII V) (n d : ℕ)
    {ι : Type} [Fintype ι] {Z : Set V} (hZ : AnalyticSetAt Z 0)
    {a : V → ℂ} (ha : AnalyticAt ℂ a 0)
    {P : V → ℂ[X]} (hP : AP P) (Q : ι → V → ℂ[X]) (hQ : ∀ i, AP (Q i))
    (hd : ∀ x ∈ Z, a x ≠ 0 → P x ≠ 0 ∧ (P x).natDegree ≤ d) :
    Restricts (0 : V) (fun x v => x ∈ Z → a x ≠ 0 → ∀ y : ℂ,
      (P x).eval y = 0 → (∀ i, (Q i x).eval y = 0) → (word n v).eval y = 0) :=
  (eliminate_tests n d hZ ha hP Q hQ hd).restricts ind

end Oka.Second
