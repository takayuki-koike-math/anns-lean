module

public import Oka.HilbertSamuelDiagram
public import Mathlib.Data.Sym.NatCard

/-! Counting monomials up to a total degree by introducing a slack variable. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}

def simplex (d n : ℕ) : Set (Fin d → ℕ) :=
  {a | ∑ j, a j ≤ n}

theorem simplex_ncard (d n : ℕ) : (simplex d n).ncard = (n + d).choose d := by
  let S : Set (Fin (d+1) → ℕ) := {a | ∑ j, a j = n}
  have e : S.ncard = (simplex d n).ncard := by
    apply Set.ncard_congr (fun a _ j => a j.succ)
    · intro a h
      change ∑ j, a j = n at h
      rw [Fin.sum_univ_succ] at h
      change ∑ j : Fin d, a j.succ ≤ n
      omega
    · intro a b u v h
      change (fun j : Fin d => a j.succ) = fun j => b j.succ at h
      change ∑ j, a j = n at u
      change ∑ j, b j = n at v
      rw [Fin.sum_univ_succ,h] at u
      rw [Fin.sum_univ_succ] at v
      funext i
      refine Fin.cases ?_ (fun k => congrFun h k) i
      omega
    · intro a h
      change ∑ j, a j ≤ n at h
      refine ⟨Fin.cons (n - ∑ j, a j) a,?_,?_⟩
      · change ∑ j, (Fin.cons (n - ∑ j, a j) a : Fin (d+1) → ℕ) j = n
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact Nat.sub_add_cancel h
      funext j
      exact Fin.cons_succ _ _ j
  have a : Nat.card (Sym (Fin (d+1)) n) = Nat.card S :=
    Nat.card_congr (Sym.equivNatSumOfFintype (Fin (d+1)) n)
  rw [Nat.card_coe_set_eq,e,Sym.natCard_sym_eq_choose,Nat.card_fin] at a
  rw [← a,show d+1+n-1 = n+d by omega,Nat.choose_symm_add]
end Oka.Grauert.HilbertSamuel
