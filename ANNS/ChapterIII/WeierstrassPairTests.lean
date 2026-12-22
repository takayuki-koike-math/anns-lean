module

public import ANNS.ChapterIII.WeierstrassTests
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Star.BigOperators

/-! # ANNS III.2.55. Real analytic tests for pair sums

Taking all ordered pairs separates the binomial moments into products of
power sums and their conjugates. Thus no analytic choice of roots is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {n : ℕ}

def pairValues (z : Fin n → ℂ) : Fin (n*n) → ℂ :=
  fun k => z (finProdFinEquiv.symm k).1 + star (z (finProdFinEquiv.symm k).2)

def pairTest {Y : Type} (a : Y → Fin n → ℂ) (j : Fin (n*n+1)) (y : Y) : ℂ :=
  (hankel (pairValues (roots (a y))) (fun _ => 1) j.val).det

theorem pair_moment (z : Fin n → ℂ) (k : ℕ) :
    (∑ u, pairValues z u ^ k) = ∑ m ∈ Finset.range (k+1),
      (∑ i, z i ^ m) * star (∑ j, z j ^ (k-m)) * (k.choose m : ℂ) := by
  have e : (∑ u, pairValues z u ^ k) =
      ∑ p : Fin n × Fin n, (z p.1 + star (z p.2)) ^ k :=
    finProdFinEquiv.symm.sum_comp (fun p : Fin n × Fin n => (z p.1 + star (z p.2)) ^ k)
  rw [e]
  simp_rw [add_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type,star_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [star_pow,Finset.mul_sum,Finset.sum_mul]

theorem analytic_pair_moment {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → Fin n → ℂ} {y : V}
    (ha : ∀ i, AnalyticAt ℝ (fun t => a t i) y) (k : ℕ) :
    AnalyticAt ℝ (fun t => ∑ u, pairValues (roots (a t)) u ^ k) y := by
  let F (m : ℕ) (t : V) :=
    (∑ i, roots (a t) i ^ m) * star (∑ j, roots (a t) j ^ (k-m)) * (k.choose m : ℂ)
  have he : (fun t => ∑ u, pairValues (roots (a t)) u ^ k) =
      ∑ m ∈ Finset.range (k+1), F m := by
    funext t
    simp only [Finset.sum_apply]
    exact pair_moment _ _
  rw [he]
  apply Finset.analyticAt_sum
  intro m _
  have h : AnalyticAt ℝ (fun t => star (∑ j, roots (a t) j ^ (k-m))) y :=
    (Complex.conjCLE.analyticAt _).comp (analytic_moment ha (k-m))
  exact ((analytic_moment ha m).mul h).mul analyticAt_const

theorem analytic_pairTest {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → Fin n → ℂ} {y : V}
    (ha : ∀ i, AnalyticAt ℝ (fun t => a t i) y) (j : Fin (n*n+1)) :
    AnalyticAt ℝ (pairTest a j) y := by
  apply analytic_det (fun t => hankel (pairValues (roots (a t))) (fun _ => 1) j.val)
  intro u v
  simp only [hankel,Matrix.of_apply,one_mul]
  exact analytic_pair_moment ha (u.val + v.val)

private theorem pair_active (u : Fin n → ℂ) :
    (Set.range fun p : Fin n × Fin n => u p.1 + star (u p.2)).ncard =
    (active (pairValues u) (fun _ => 1)).card := by
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨finProdFinEquiv p,Finset.mem_univ _,?_⟩,one_ne_zero⟩
    simp only [pairValues,Equiv.symm_apply_apply]
  intro hw
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
  exact ⟨finProdFinEquiv.symm k,rfl⟩

theorem pair_count {u v : Fin n → ℂ}
    (h : ∀ j : Fin (n*n+1), (hankel (pairValues u) (fun _ => 1) j.val).det = 0 ↔
      (hankel (pairValues v) (fun _ => 1) j.val).det = 0) :
    (Set.range fun p : Fin n × Fin n => u p.1 + star (u p.2)).ncard =
    (Set.range fun p : Fin n × Fin n => v p.1 + star (v p.2)).ncard := by
  rw [pair_active,pair_active]
  exact active_card_eq h

end ANNS.ChapterIII.Triangulations.WeierstrassLift
