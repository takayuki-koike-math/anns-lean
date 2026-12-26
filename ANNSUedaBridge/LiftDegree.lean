module

public import ANNSUedaBridge.LiftStalks
public import ANNSUedaBridge.LiftPolynomial

/-! # ANNS IV.8.8. Effect of a homogeneous correction on the closed jets -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open JetTopology.FormalPrinciple.Change
open Tower JetStage
namespace ComparisonJet


variable {A B : ANM} {r n m k : ℕ}

abbrev Tuple (A : ANM) (r n : ℕ) := Fin r → Coord A n

def project (A : ANM) (h : m ≤ n) (x : Tuple A r n) : Tuple A r m :=
  fun i => cut A h (x i)

def reindex (f : A ⟶ B) (n : ℕ) (x : Tuple B r n) : Tuple A r n :=
  fun i => along f n (x i)

theorem project_self (x : Tuple A r n) : project A (le_refl n) x = x :=
  funext fun i => cut_self (x i)

theorem project_twice (h : k ≤ m) (d : m ≤ n) (x : Tuple A r n) :
    project A h (project A d x) = project A (h.trans d) x :=
  funext fun i => cut_cut h d (x i)

theorem project_reindex (f : A ⟶ B) (h : m ≤ n) (x : Tuple B r n) :
    project A h (reindex f n x) = reindex f m (project B h x) :=
  funext fun i => cut_along f h (x i)

theorem project_linear (h : m ≤ n) (T : Matrix (Fin r) (Fin r) ℂ) (x : Tuple A r n) :
    project A h (linear T (coeff A n) x) = linear T (coeff A m) (project A h x) := by
  have e : (cut A h).comp (coeff A n) = coeff A m := pull_coeff _
  unfold project
  rw [linear_map,e]

theorem project_eval (h : m ≤ n) (Q : Poly r k) (x : Tuple A r n) :
    project A h (evaluate Q (coeff A n) x) = evaluate Q (coeff A m) (project A h x) := by
  have e : (cut A h).comp (coeff A n) = coeff A m := pull_coeff _
  unfold project
  rw [evaluate_map,e]

theorem reindex_eval (f : A ⟶ B) (Q : Poly r k) (x : Tuple B r n) :
    reindex f n (evaluate Q (coeff B n) x) = evaluate Q (coeff A n) (reindex f n x) := by
  have e : (along f n).comp (coeff B n) = coeff A n := pull_coeff _
  unfold reindex
  rw [evaluate_map,e]

theorem project_add (h : m ≤ n) (x y : Tuple A r n) :
    project A h (x+y) = project A h x + project A h y :=
  funext fun i => map_add _ (x i) (y i)

theorem project_sub (h : m ≤ n) (x y : Tuple A r n) :
    project A h (x-y) = project A h x - project A h y :=
  funext fun i => map_sub _ (x i) (y i)

theorem reindex_add (f : A ⟶ B) (x y : Tuple B r n) :
    reindex f n (x+y) = reindex f n x + reindex f n y :=
  funext fun i => map_add _ (x i) (y i)

theorem reindex_sub (f : A ⟶ B) (x y : Tuple B r n) :
    reindex f n (x-y) = reindex f n x - reindex f n y :=
  funext fun i => map_sub _ (x i) (y i)

abbrev imageIdeal (A : ANM) (n : ℕ) (p : A.I.base) : Ideal (Jet (A.I.atPoint p.val) n) :=
  (A.I.atPoint p.val).map (Tower.take (A.I.atPoint p.val) n)

theorem image_nil (A : ANM) (n : ℕ) (p : A.I.base) : imageIdeal A n p ^ (n+1) = ⊥ := by
  unfold imageIdeal Tower.take
  rw [← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]

theorem value_mem (p : A.I.base) (h : m ≤ n) {x : Coord A n} (e : cut A h x = 0) :
    value A n p x ∈ imageIdeal A n p ^ (m+1) := by
  have d : Tower.lower (A.I.atPoint p.val) h (value A n p x) = 0 := by
    rw [← value_cut,e,map_zero]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (value A n p x)
  rw [← ha] at d ⊢
  have t : a ∈ A.I.atPoint p.val ^ (m+1) := Ideal.Quotient.eq_zero_iff_mem.mp d
  unfold imageIdeal
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ t

theorem value_zero_part (p : A.I.base) {x : Tuple A r n}
    (e : project A (Nat.zero_le n) x = 0) (i : Fin r) : value A n p (x i) ∈ imageIdeal A n p := by
  have h := value_mem p (Nat.zero_le n) (x:=x i) (congrFun e i)
  rwa [zero_add,pow_one] at h

/-- No term of a degree-k correction survives in a jet of order below k. -/
theorem eval_below (Q : Poly r k) (h : n < k) {x : Tuple A r n}
    (hx : project A (Nat.zero_le n) x = 0) : evaluate Q (coeff A n) x = 0 := by
  funext i
  apply coord_ext
  intro p
  have e := eval_power ((value A n p).comp (coeff A n)) (imageIdeal A n p)
    (value_zero_part p hx) (poly_mem Q i)
  have z := (Ideal.pow_le_pow_right (I:=imageIdeal A n p) (show n+1 ≤ k from h)) e
  rw [image_nil,Ideal.mem_bot] at z
  change value A n p (MvPolynomial.eval₂Hom _ _ _) = value A n p 0
  rw [map_zero,MvPolynomial.map_eval₂Hom]
  exact z

/-- In degree n the value of a degree-n correction depends only on the first jet. -/
theorem eval_first (Q : Poly r n) (h : 1 ≤ n) {x y : Tuple A r n}
    (hx : project A (Nat.zero_le n) x = 0) (hy : project A (Nat.zero_le n) y = 0)
    (e : project A h x = project A h y) : evaluate Q (coeff A n) x = evaluate Q (coeff A n) y := by
  funext i
  apply coord_ext
  intro p
  have d (j : Fin r) : value A n p (x j) - value A n p (y j) ∈ imageIdeal A n p ^ 2 := by
    rw [← map_sub]
    apply value_mem p h
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun e j)
  have s := eval_gain ((value A n p).comp (coeff A n)) (imageIdeal A n p)
    (value_zero_part p hx) (value_zero_part p hy) d (poly_mem Q i)
  rw [image_nil,Ideal.mem_bot,sub_eq_zero] at s
  unfold evaluate
  rw [MvPolynomial.map_eval₂Hom,MvPolynomial.map_eval₂Hom]
  exact s

end ComparisonJet
end
end ANNS.ChapterIV
