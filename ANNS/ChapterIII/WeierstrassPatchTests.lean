module

public import ANNS.ChapterIII.WeierstrassPolynomialTests
public import ANNS.ChapterIII.WeierstrassPatchRules

/-! # Local analytic rules for root and pair tests with patched coefficients

The tests are polynomials on the finite space of coefficient data.
Substitute the patched coefficients in the squared absolute value of
each test and use its sign rule to detect vanishing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsRealPolynomial.patch_substitution [Fintype J] {g : (J → ℝ) → ℝ}
    (hg : IsRealPolynomial g) {u : E → J → ℝ} (hu : ∀ j, Patch (fun y => u y j)) :
    Patch (fun y => g (u y)) := by
  induction hg with
  | const c => exact Patch.const c
  | linear L =>
    let e (i j : J) : ℝ := if i = j then 1 else 0
    have hv (v : J → ℝ) : v = ∑ i, v i • e i := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_ite,mul_one,mul_zero]
      simp
    have he : (fun y => L (u y)) = (fun y => ∑ i, u y i * L (e i)) := by
      funext y
      exact (congrArg L (hv (u y))).trans (by simp only [map_sum,map_smul,smul_eq_mul])
    change Patch (fun y => L (u y))
    rw [he]
    exact Patch.sum Finset.univ (f := fun i y => u y i * L (e i))
      (fun i _ => (hu i).mul (Patch.const _))
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem IsPolyC.patch_zero_rule [Fintype J] {g : (J → ℝ) → ℂ}
    (hg : IsPolyC g) {u : E → J → ℝ} (hu : ∀ j, Patch (fun y => u y j)) (x : E) :
    Rule x (fun y z => g (u y) = 0 ↔ g (u z) = 0) := by
  refine ((hg.normSq.patch_substitution (u := u) hu).sign x).imp ?_
  intro y z h
  simpa only [Complex.normSq_eq_zero] using h.zero

variable {I : Type} [Finite I] {n d : ℕ} {A : E → Fin n → ℝ} {B : I → Fin d → E → ℝ}

theorem patch_tests (ha : ∀ i, Patch (fun x => A x i)) (hb : ∀ i j, Patch (B i j)) (x : E) :
    let a := fun y i => (A y i : ℂ)
    let b := fun i j y => (B i j y : ℂ)
    Rule x (fun y z => (∀ t, test a b t y = 0 ↔ test a b t z = 0) ∧
      (∀ j, pairTest a j y = 0 ↔ pairTest a j z = 0)) := by
  intro a b
  let _ := Fintype.ofFinite I
  let K := Fin n ⊕ (I × Fin d)
  let u (y : E) : K → ℝ := Sum.elim (A y) (fun ij => B ij.1 ij.2 y)
  have hu : ∀ j, Patch (fun y => u y j) := by
    rintro (j|⟨i,j⟩)
    · exact ha j
    exact hb i j
  let C (v : K → ℝ) (i : Fin n) : ℂ := v (Sum.inl i)
  let D (i : I) (j : Fin d) (v : K → ℝ) : ℂ := v (Sum.inr (i,j))
  have hc (i : Fin n) : IsPolyC (fun v => C v i) :=
    IsPolyC.ofReal (IsRealPolynomial.linear
      (ContinuousLinearMap.proj (Sum.inl i) : (K → ℝ) →L[ℝ] ℝ))
  have hd (i : I) (j : Fin d) : IsPolyC (D i j) :=
    IsPolyC.ofReal (IsRealPolynomial.linear
      (ContinuousLinearMap.proj (Sum.inr (i,j)) : (K → ℝ) →L[ℝ] ℝ))
  have he (t : Option I × Fin (n+1)) (y : E) : test a b t y = test C D t (u y) := by
    obtain ⟨s,m⟩ := t
    cases s <;> rfl
  refine Rule.and ?_ ?_
  · apply Rule.all (P := fun t y z => test a b t y = 0 ↔ test a b t z = 0)
    intro t
    refine ((poly_test (a := C) (b := D) hc hd t).patch_zero_rule (u := u) hu x).imp ?_
    intro y z h
    rw [he t y,he t z]
    exact h
  apply Rule.all (P := fun j y z => pairTest a j y = 0 ↔ pairTest a j z = 0)
  intro j
  exact (poly_pairTest (a := C) hc j).patch_zero_rule (u := u) hu x

end ANNS.ChapterIII.Triangulations.WeierstrassLift
