module

public import ANNSUedaBridge.SchroederRecursion

/-! # ANNS III.3.10. The unique formal series under nonresonance (253) -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


/-- Includes the nonzero multiplier, explicitly assumed before (253). -/
def Nonresonant (μ : ℂ) : Prop := μ ≠ 0 ∧ ∀ n : ℕ, 0 < n → μ^n ≠ 1

theorem Nonresonant.sub_ne (h : Nonresonant μ) (hn : 2 ≤ n) : μ^n - μ ≠ 0 := by
  have v : μ^n - μ = (μ^(n-1)-1) * μ := by
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [v]
  exact mul_ne_zero (sub_ne_zero.mpr (h.2 _ (by omega))) h.1

theorem product_eq (xs : List ℕ) (u : ∀ j ∈ xs, b j = c j) :
    complexVertexProduct b xs = complexVertexProduct c xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [complexVertexProduct]
    rw [u i (by simp),ih (fun j hj => u j (List.mem_cons_of_mem i hj))]

theorem depends_on_earlier (a : ℕ → ℂ) (u : ∀ j < n, b j = c j) :
    nonlinear a b n = nonlinear a c n :=
  Finset.sum_congr rfl fun xs h => congrArg (a xs.length * ·)
    (product_eq xs (fun j e => u j (coefficient_part_lt n xs h j e).2))

def next (a : ℕ → ℂ) (μ : ℂ) (n : ℕ) (v : ∀ j, j < n → ℂ) : ℂ :=
  if n = 0 then 0 else if 2 ≤ n then
    nonlinear a (fun j => if hj : j < n then v j hj else 0) n / (μ^n - μ) else 1

def coefficients (a : ℕ → ℂ) (μ : ℂ) : ℕ → ℂ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℂ) (next a μ)

theorem step (a : ℕ → ℂ) (μ : ℂ) (n : ℕ) :
    coefficients a μ n = next a μ n (fun j _ => coefficients a μ j) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (next a μ) n

theorem recursion (a : ℕ → ℂ) (h : Nonresonant μ) : Recursion a μ (coefficients a μ) := by
  refine ⟨by rw [step];simp [next],by rw [step];simp [next],?_⟩
  intro n hn
  rw [step a μ n,next,ite_eq_right (by omega : n ≠ 0),ite_eq_left hn,mul_div_cancel₀ _ (h.sub_ne hn)]
  exact depends_on_earlier _ (fun j hj => dite_eq_left hj)

theorem Recursion.unique (h : Nonresonant μ) (v : Recursion a μ b)
    (w : Recursion a μ c) : b = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases t : 2 ≤ n
    · apply mul_left_cancel₀ (h.sub_ne t)
      rw [v.step n t,w.step n t]
      exact depends_on_earlier _ ih
    interval_cases n
    · exact v.zero.trans w.zero.symm
    exact v.one.trans w.one.symm

end Schroeder

end
end ANNS.ChapterIII.Dynamics
