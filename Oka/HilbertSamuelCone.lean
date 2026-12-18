module

public import Oka.HilbertSamuelSimplex

/-! Translations of standard monomials and intersections of principal monomial cones. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {D E : Set (Term d r)} {t u : Term d r}

def cone (t : Term d r) : Set (Term d r) :=
  {u | u.1 = t.1 ∧ t.2 ≤ u.2}

theorem mem_cone (t : Term d r) : t ∈ cone t := ⟨rfl,le_rfl⟩

theorem cone_inter (t u : Term d r) :
    cone t ∩ cone u = ∅ ∨ ∃ v, cone t ∩ cone u = cone v := by
  by_cases e : t.1 = u.1
  · right
    refine ⟨(u.1,t.2 ⊔ u.2),?_⟩
    ext w
    simp only [cone,mem_inter_iff,mem_ofPred_eq,e,sup_le_iff]
    tauto
  left
  exact Set.eq_empty_of_forall_notMem fun _ h => e (h.1.1.symm.trans h.2.1)

theorem shifted (t : Term d r) (a : Fin d → ℕ) :
    deg (t.1,t.2 + a) = deg t + ∑ j, a j := by
  simp only [deg,Pi.add_apply,Finset.sum_add_distrib]

theorem cone_count (t : Term d r) (h : deg t ≤ n) :
    count (cone t) n = (n + d - deg t).choose d := by
  rw [show n + d - deg t = n - deg t + d by omega,← simplex_ncard]
  symm
  apply Set.ncard_congr (fun a _ => (t.1,t.2 + a))
  · intro a h'
    change ∑ j, a j ≤ n - deg t at h'
    refine ⟨⟨rfl,fun j => Nat.le_add_right _ _⟩,?_⟩
    change deg (t.1,t.2 + a) ≤ n
    rw [shifted]
    omega
  · intro a b _ _ e
    exact add_left_cancel (congrArg Prod.snd e)
  rintro ⟨i,a⟩ ⟨⟨e,l⟩,k⟩
  have j : t.2 + (a - t.2) = a := funext fun j => Nat.add_sub_of_le (l j)
  have v : (t.1,t.2 + (a - t.2)) = (i,a) := Prod.ext e.symm j
  refine ⟨a - t.2,?_,v⟩
  change deg (i,a) ≤ n at k
  rw [← v,shifted] at k
  change ∑ j, (a - t.2) j ≤ n - deg t
  omega
end Oka.Grauert.HilbertSamuel
