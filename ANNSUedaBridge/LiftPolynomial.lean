module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-! # ANNS IV.8.8. Homogeneous corrections in an ideal filtration -/

@[expose] public section
namespace ANNS.ChapterIV
noncomputable section
set_option maxHeartbeats 650000
set_option Elab.async false
open scoped Classical
namespace ComparisonJet
open MvPolynomial


variable {r n : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- One homogeneous polynomial per transverse coordinate. -/
abbrev Poly (r n : ℕ) :=
  Fin r → {p : MvPolynomial (Fin r) ℂ // p.IsHomogeneous n}

def evaluate (Q : Poly r n) (c : ℂ →+* R) (x : Fin r → R) : Fin r → R :=
  fun i => eval₂Hom c x (Q i).val

def linear (T : Matrix (Fin r) (Fin r) ℂ) (c : ℂ →+* R)
    (x : Fin r → R) : Fin r → R := fun i => ∑ j, c (T i j) * x j

theorem evaluate_map (Q : Poly r n) (c : ℂ →+* R) (f : R →+* S) (x : Fin r → R) :
    (fun i => f (evaluate Q c x i)) = evaluate Q (f.comp c) (fun i => f (x i)) :=
  funext fun i => map_eval₂Hom c x f (Q i).val

theorem linear_map (T : Matrix (Fin r) (Fin r) ℂ) (c : ℂ →+* R)
    (f : R →+* S) (x : Fin r → R) :
    (fun i => f (linear T c x i)) = linear T (f.comp c) (fun i => f (x i)) := by
  funext i
  simp only [linear,map_sum,map_mul,RingHom.comp_apply]

theorem linear_add (T : Matrix (Fin r) (Fin r) ℂ) (c : ℂ →+* R) (x y : Fin r → R) :
    linear T c (x + y) = linear T c x + linear T c y := by
  funext i
  simp only [linear,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem linear_sub (T : Matrix (Fin r) (Fin r) ℂ) (c : ℂ →+* R) (x y : Fin r → R) :
    linear T c (x - y) = linear T c x - linear T c y := by
  funext i
  simp only [linear,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

/-- The identity in the independent transverse variables, before evaluation. -/
def Intertwines (T : Matrix (Fin r) (Fin r) ℂ) (P Q : Poly r n) : Prop :=
  evaluate Q C (linear T C X) = linear T C (evaluate P C X)

theorem Intertwines.eval {T : Matrix (Fin r) (Fin r) ℂ} {P Q : Poly r n}
    (h : Intertwines T P Q) (c : ℂ →+* R) (x : Fin r → R) :
    evaluate Q c (linear T c x) = linear T c (evaluate P c x) := by
  have hc : (eval₂Hom c x).comp C = c := RingHom.ext (eval₂Hom_C c x)
  have hx : (fun i => eval₂Hom c x (X i)) = x := funext (eval₂Hom_X' c x)
  have e := congrArg (fun t i => eval₂Hom c x (t i)) h
  change (fun i => eval₂Hom c x (evaluate Q C (linear T C X) i)) =
    (fun i => eval₂Hom c x (linear T C (evaluate P C X) i)) at e
  rw [evaluate_map,linear_map,linear_map,evaluate_map,hc,hx] at e
  exact e

theorem eval_power (c : ℂ →+* R) (I : Ideal R) {x : Fin r → R} (hx : ∀ i, x i ∈ I)
    {p : MvPolynomial (Fin r) ℂ} (hp : p ∈ idealOfVars (Fin r) ℂ ^ n) :
    eval₂Hom c x p ∈ I ^ n := by
  have le : Ideal.map (eval₂Hom c x) (idealOfVars (Fin r) ℂ) ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Ideal.mem_comap.mpr ((eval₂Hom_X' c x i).symm ▸ hx i))
  have h := Ideal.mem_map_of_mem (eval₂Hom c x) hp
  rw [Ideal.map_pow] at h
  exact (pow_le_pow_left' le n) h

theorem eval_mod (c : ℂ →+* R) (I : Ideal R) {x y : Fin r → R}
    (h : ∀ i, x i - y i ∈ I) (p : MvPolynomial (Fin r) ℂ) :
    eval₂Hom c x p - eval₂Hom c y p ∈ I := by
  have e : (fun i => Ideal.Quotient.mk I (x i)) = fun i => Ideal.Quotient.mk I (y i) :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_eval₂Hom,map_eval₂Hom,e,sub_self]

/-- For arguments in the ideal that agree to first order, evaluation gains one
order on every power of the ideal of the origin. -/
theorem eval_gain (c : ℂ →+* R) (I : Ideal R) {x y : Fin r → R}
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (h : ∀ i, x i - y i ∈ I ^ 2)
    {p : MvPolynomial (Fin r) ℂ} (hp : p ∈ idealOfVars (Fin r) ℂ ^ n) :
    eval₂Hom c x p - eval₂Hom c y p ∈ I ^ (n+1) := by
  induction n generalizing p with
  | zero =>
    rw [zero_add,pow_one]
    exact eval_mod c I (fun i => I.sub_mem (hx i) (hy i)) p
  | succ n ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      have hb' : eval₂Hom c x b ∈ I := by
        have e := eval_power (n:=1) c I hx (p:=b) (by rw [pow_one]; exact hb)
        rwa [pow_one] at e
      have h₁ := Ideal.mul_mem_mul (ih ha) hb'
      have h₂ := Ideal.mul_mem_mul (eval_power c I hy ha) (eval_mod c _ h b)
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      rw [map_mul,map_mul,← sub_add_sub_cancel _ (eval₂Hom c y a * eval₂Hom c x b),
        ← sub_mul,← mul_sub]
      exact (I ^ (n+1+1)).add_mem h₁ h₂
    · intro a b ha hb
      rw [map_add,map_add,add_sub_add_comm]
      exact (I ^ (n+1+1)).add_mem ha hb

theorem poly_mem (Q : Poly r n) (i : Fin r) :
    (Q i).val ∈ idealOfVars (Fin r) ℂ ^ n := by
  apply (mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  exact (Q i).property.coeff_eq_zero hd.ne

end ComparisonJet
end
end ANNS.ChapterIV
