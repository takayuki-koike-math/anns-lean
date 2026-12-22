module

public import ANNS.ChapterIII.WeierstrassPolynomialBasic
public import ANNS.ChapterIII.WeierstrassPairTests

/-! # ANNS III.2.55. Polynomial tests for a real parameter space

Both components of each complex test are real polynomials in the parameters.
Symmetric power sums express the Hankel entries without requiring polynomial
branches of the roots. The pair sums use real polynomiality of conjugation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def IsPolyC (f : V → ℂ) : Prop :=
  IsRealPolynomial (fun x => (f x).re) ∧ IsRealPolynomial (fun x => (f x).im)

namespace IsPolyC

variable {f g : V → ℂ}

theorem const (c : ℂ) : IsPolyC (fun _ : V => c) :=
  ⟨IsRealPolynomial.const c.re,IsRealPolynomial.const c.im⟩

theorem ofReal {f : V → ℝ} (h : IsRealPolynomial f) : IsPolyC (fun x => (f x : ℂ)) :=
  ⟨h,IsRealPolynomial.const 0⟩

private theorem neg_real {p : V → ℝ} (h : IsRealPolynomial p) : IsRealPolynomial (fun x => -p x) := by
  have he : IsRealPolynomial (fun x => (-1 : ℝ) * p x) := (IsRealPolynomial.const (-1)).mul h
  simpa only [neg_one_mul] using he

theorem add (hf : IsPolyC f) (hg : IsPolyC g) : IsPolyC (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem mul (hf : IsPolyC f) (hg : IsPolyC g) : IsPolyC (fun x => f x * g x) := by
  simp only [IsPolyC,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  exact ⟨(hf.1.mul hg.1).add (neg_real (hf.2.mul hg.2)),
    (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem conj (h : IsPolyC f) : IsPolyC (fun x => star (f x)) := by
  simp only [IsPolyC,Complex.star_def,Complex.conj_re,Complex.conj_im]
  exact ⟨h.1,neg_real h.2⟩

theorem normSq (h : IsPolyC f) : IsRealPolynomial (fun x => Complex.normSq (f x)) := by
  simp only [Complex.normSq_apply]
  exact (h.1.mul h.1).add (h.2.mul h.2)

theorem sum {α : Type} (s : Finset α) {f : α → V → ℂ} (h : ∀ i ∈ s, IsPolyC (f i)) :
    IsPolyC (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert.mpr (.inr hj)))

theorem prod {α : Type} (s : Finset α) {f : α → V → ℂ} (h : ∀ i ∈ s, IsPolyC (f i)) :
    IsPolyC (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert.mpr (.inr hj)))

end IsPolyC

variable {I : Type} {n d : ℕ} {a : V → Fin n → ℂ} {b : I → Fin d → V → ℂ}

section Moments
open MvPolynomial

theorem poly_eval (ha : ∀ i, IsPolyC (fun t => a t i)) (P : MvPolynomial (Fin n) ℂ) :
    IsPolyC (fun t => aeval (a t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact IsPolyC.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (ha j)

theorem poly_symmetric_roots (ha : ∀ i, IsPolyC (fun t => a t i))
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsSymmetric) :
    IsPolyC (fun t => aeval (roots (a t)) P) := by
  obtain ⟨Q,hQ⟩ := (esymmAlgHom_fin_bijective ℂ n).2 ⟨P,hP⟩
  have he : aeval (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1)) Q = P :=
    (esymmAlgHom_apply Q).symm.trans (congrArg Subtype.val hQ)
  rw [← he]
  simp only [comp_aeval_apply,polynomial_elementary_roots]
  apply poly_eval _ Q
  intro i
  simp only [div_eq_mul_inv]
  exact (ha ⟨n - (i.val + 1),by omega⟩).mul (IsPolyC.const _)

theorem poly_moment (ha : ∀ i, IsPolyC (fun t => a t i)) (k : ℕ) :
    IsPolyC (fun t => ∑ i, roots (a t) i ^ k) := by
  simpa only [psum,map_sum,map_pow,aeval_X] using
    poly_symmetric_roots ha _ (psum_isSymmetric (Fin n) ℂ k)

end Moments

theorem poly_det {k : ℕ} (M : V → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ i j, IsPolyC (fun t => M t i j)) :
    IsPolyC (fun t => (M t).det) := by
  let F (σ : Equiv.Perm (Fin k)) (t : V) :=
    (Equiv.Perm.sign σ : ℤ) * ∏ j, M t (σ j) j
  have he : (fun t => (M t).det) = (fun t => ∑ σ, F σ t) := by
    funext t
    simp only [Matrix.det_apply',F]
  rw [he]
  apply IsPolyC.sum Finset.univ (f := F)
  intro σ _
  exact (IsPolyC.const (V := V) ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
    (IsPolyC.prod Finset.univ (f := fun j t => M t (σ j) j) fun j _ => h _ _)

theorem poly_weighted (ha : ∀ i, IsPolyC (fun t => a t i))
    (hb : ∀ i j, IsPolyC (b i j)) (s : Option I) (m : ℕ) :
    IsPolyC (fun t => ∑ u, testWeight b s t (roots (a t) u) * roots (a t) u ^ m) := by
  cases s with
  | none =>
    simp only [testWeight,one_mul]
    exact poly_moment ha m
  | some i =>
    let F (j : Fin d) (t : V) := b i j t * ∑ u, roots (a t) u ^ (j.val + m)
    have he : (fun t => ∑ u, testWeight b (some i) t (roots (a t) u) *
        roots (a t) u ^ m) = (fun t => ∑ j, F j t) := by
      funext t
      simp only [testWeight,cutValue,Finset.sum_mul,F,Finset.mul_sum,pow_add,mul_assoc]
      exact Finset.sum_comm
    rw [he]
    exact IsPolyC.sum Finset.univ (f := F) fun j _ =>
      (hb i j).mul (poly_moment ha (j.val + m))

theorem poly_test (ha : ∀ i, IsPolyC (fun t => a t i))
    (hb : ∀ i j, IsPolyC (b i j)) (s : Option I × Fin (n+1)) :
    IsPolyC (test a b s) := by
  apply poly_det (fun t => hankel (roots (a t)) (testWeight b s.1 t) s.2.val)
  exact fun i j => poly_weighted ha hb s.1 (i.val + j.val)

theorem poly_pair_moment (ha : ∀ i, IsPolyC (fun t => a t i)) (k : ℕ) :
    IsPolyC (fun t => ∑ u, pairValues (roots (a t)) u ^ k) := by
  let F (m : ℕ) (t : V) :=
    (∑ i, roots (a t) i ^ m) * star (∑ j, roots (a t) j ^ (k-m)) * (k.choose m : ℂ)
  have he : (fun t => ∑ u, pairValues (roots (a t)) u ^ k) =
      (fun t => ∑ m ∈ Finset.range (k+1), F m t) := funext fun t => pair_moment (roots (a t)) k
  rw [he]
  exact IsPolyC.sum (Finset.range (k+1)) (f := F) fun m _ =>
    ((poly_moment ha m).mul (poly_moment ha (k-m)).conj).mul (IsPolyC.const _)

theorem poly_pairTest (ha : ∀ i, IsPolyC (fun t => a t i)) (j : Fin (n*n+1)) :
    IsPolyC (pairTest a j) := by
  apply poly_det (fun t => hankel (pairValues (roots (a t))) (fun _ => 1) j.val)
  intro u v
  simp only [hankel,Matrix.of_apply,one_mul]
  exact poly_pair_moment ha (u.val + v.val)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
