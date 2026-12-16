module

public import Oka.GrauertSums

/-! A row estimate for an infinite matrix over the base algebra. Only the
rows past the cutoff must be small, uniformly for all the seminorms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Summation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [Ring A]
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
variable {S : Gauge A}


namespace Gauge

def probes (S : Gauge A) : Probes S.Space :=
  ⟨S.ι,S.Entry,inferInstance,inferInstance,S.rows.subtype,S.emb⟩

def weight (m : ℕ → S.Space) (n : ℕ) : A →+ S.Space where
  toFun a := S.times a (m n)
  map_zero' := S.ext fun j => by simp
  map_add' a b := S.ext fun j => by simp [add_mul]

def Uniform (m : ℕ → S.Space) (c : ℝ) := ∀ n i, ‖(m n).val i‖ ≤ c

theorem Uniform.control {m : ℕ → S.Space} {c : ℝ} (h : Uniform m c) (hc : 0 ≤ c) :
    Bounded S.probes (weight m) S := fun i =>
  ⟨i,c,hc,fun n a => (S.times_bound a (m n) i).trans
    (mul_le_mul_of_nonneg_left (h n i) (norm_nonneg _))⟩

def tail (m : ℕ → S.Space) (N n : ℕ) := if n < N then 0 else m n

theorem tail_small {m : ℕ → S.Space} {N : ℕ}
    (h : ∀ n ≥ N, ∀ i, ‖(m n).val i‖ ≤ 1/2) :
    Uniform (tail m N) (1/2) := by
  intro n i
  unfold tail
  split
  · change ‖(0 : S.Entry i)‖ ≤ 1/2
    norm_num
  · exact h n (by omega) i

theorem operator_bound {m : ℕ → S.Space} {c : ℝ} (h : Uniform m c) (hc : 0 ≤ c)
    (i : S.ι) (x : S.Space) :
    ‖((h.control hc).sum x).val i‖ ≤ c * ‖x.val i‖ := by
  rw [mul_comm]
  exact (h.control hc).estimate x i i c (fun n a => (S.times_bound a (m n) i).trans
    (mul_le_mul_of_nonneg_left (h n i) (norm_nonneg _)))

variable [Module A H]

def mult (t : ℕ → H) (n : ℕ) : A →+ H where
  toFun a := a • t n
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _

variable {t : ℕ → H} {D : Probes H} [ContinuousConstSMul A H]

theorem sum_times (u : Bounded D (mult t) S) (a : A) (x : S.Space) :
    u.sum (S.times a x) = a • u.sum x := by
  apply HasSum.unique (u.computes _)
  have e : HasSum (fun i => S.coeff i x • t i) (u.sum x) := u.computes _
  convert e.const_smul a using 1
  funext n
  change S.coeff n (S.times a x) • t n = _
  rw [coeff_times,mul_smul]

theorem evaluate {m : ℕ → S.Space} {c : ℝ} (h : Uniform m c) (hc : 0 ≤ c)
    (u : Bounded D (mult t) S) (x : S.Space) :
    HasSum (fun n => S.coeff n x • u.sum (m n)) (u.sum ((h.control hc).sum x)) := by
  convert ((h.control hc).computes x).map u.sum u.continuous using 1
  funext n
  exact (sum_times u _ _).symm

theorem finite_head {N : ℕ} {m : ℕ → S.Space} {c : ℝ}
    (h : Uniform m c) (hc : 0 ≤ c) (k : Uniform (tail m N) (1/2))
    (u : Bounded D (mult t) S) (x : S.Space) :
    u.sum ((h.control hc).sum x - (k.control (by norm_num)).sum x) =
      ∑ i : Fin N, S.coeff i.val x • u.sum (m i.val) := by
  rw [map_sub,Fin.sum_univ_eq_sum_range (fun i => S.coeff i x • u.sum (m i))]
  apply HasSum.unique ((evaluate h hc u x).sub (evaluate k (by norm_num) u x))
  have e : HasSum (fun n => S.coeff n x • u.sum (m n) - S.coeff n x • u.sum (tail m N n))
      (∑ n ∈ Finset.range N, (S.coeff n x • u.sum (m n) - S.coeff n x • u.sum (tail m N n))) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range N)
      (f := fun n => S.coeff n x • u.sum (m n) - S.coeff n x • u.sum (tail m N n))
      (by intro n hn; simp only [Finset.mem_range] at hn; simp [tail,hn])
  convert e using 1
  apply Finset.sum_congr rfl
  intro n hn
  simp [tail,Finset.mem_range.mp hn]

end Gauge

end Oka.Grauert.Summation
