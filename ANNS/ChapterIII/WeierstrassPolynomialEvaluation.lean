module

public import ANNS.ChapterIII.WeierstrassPolynomialBasic

/-! # ANNS III.2.55. Multivariate polynomial evaluation and homogenization

Polynomial substitution and homogenization work in any real normed space.
Only the coordinate presentation uses a finite type of variables. The scaling
formula for homogenization holds at zero as well as at nonzero scales.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.IsRealPolynomial

variable {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eval {a : σ → E → ℝ} (h : ∀ i, IsRealPolynomial (a i)) (p : MvPolynomial σ ℝ) :
    IsRealPolynomial (fun x => MvPolynomial.eval (fun i => a i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (h i)

theorem coordinates [Fintype σ] (p : MvPolynomial σ ℝ) :
    IsRealPolynomial (fun x : σ → ℝ => MvPolynomial.eval x p) :=
  eval (a := fun i (x : σ → ℝ) => x i)
    (fun i => linear (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ)) p

theorem homogenize {f : E → ℝ} (h : IsRealPolynomial f) :
    ∃ (n : ℕ) (P : E × ℝ → ℝ), IsRealPolynomial P ∧
      ∀ (x : E) (t : ℝ), P (t • x,t) = t ^ n * f x := by
  have ht : IsRealPolynomial (fun z : E × ℝ => z.2) := linear (ContinuousLinearMap.snd ℝ E ℝ)
  induction h with
  | const c =>
    refine ⟨0,fun _ => c,const c,?_⟩
    intro x t
    rw [pow_zero,one_mul]
  | linear L =>
    refine ⟨1,fun z => L z.1,linear (L.comp (ContinuousLinearMap.fst ℝ E ℝ)),?_⟩
    intro x t
    simp only [map_smul,smul_eq_mul,pow_one]
  | add _ _ ih jh =>
    obtain ⟨n,P,hP,hp⟩ := ih
    obtain ⟨m,Q,hQ,hq⟩ := jh
    refine ⟨max n m,fun z => z.2 ^ (max n m - n) * P z + z.2 ^ (max n m - m) * Q z,
      ((ht.pow _).mul hP).add ((ht.pow _).mul hQ),?_⟩
    intro x t
    have hn : max n m - n + n = max n m := Nat.sub_add_cancel (le_max_left n m)
    have hm : max n m - m + m = max n m := Nat.sub_add_cancel (le_max_right n m)
    simp only [hp,hq,← mul_assoc,← pow_add,hn,hm,mul_add]
  | mul _ _ ih jh =>
    obtain ⟨n,P,hP,hp⟩ := ih
    obtain ⟨m,Q,hQ,hq⟩ := jh
    refine ⟨n+m,fun z => P z * Q z,hP.mul hQ,?_⟩
    intro x t
    simp only [hp,hq,pow_add]
    exact mul_mul_mul_comm _ _ _ _

end ANNS.ChapterIII.Triangulations.WeierstrassLift.IsRealPolynomial
