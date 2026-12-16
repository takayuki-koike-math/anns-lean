module

public import Oka.ShellFunctions
public import Oka.EmbeddedStein
public import Oka.AmbientSeries

/-! A normal convergence criterion for series of global holomorphic functions
on a possibly singular space, with stage-dependent ambient norms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


namespace Tower
variable (E : Tower A)

def Weights (ε : ℕ → ℝ) := (∀ n, 0 < ε n) ∧ (∀ n, ε n ≤ (1/2:ℝ)^n) ∧
  ∀ a : ℕ → A.Global, (∀ n, (E.P n).Tiny (a n) (ε n)) →
    ∃ b : A.Global, ∀ x : X, HasSum (fun n => A.val (a n) x) (A.val b x)

theorem weights (H : IsStein A) : ∃ ε, E.Weights ε := by
  choose C hc ht using fun n => (E.P n).transfer (E.P (n+1)) H (E.space n)
  let ε : ℕ → ℝ := Nat.rec 1 (fun n a => a / 2 / (C n + 1))
  have he (n) : 0 < ε n := by
    induction n with
    | zero => exact one_pos
    | succ n ih =>
      change 0 < ε n / 2 / (C n + 1)
      have := hc n
      positivity
  have hv (n) : (C n + 1) * ε (n+1) = ε n / 2 :=
    mul_div_cancel₀ _ (ne_of_gt (by have := hc n; positivity))
  have hr (n) : C n * ε (n+1) ≤ ε n / 2 := by linarith [hv n,he (n+1)]
  refine ⟨ε,he,?_,?_⟩
  · intro n
    induction n with
    | zero => rw [pow_zero]; exact le_rfl
    | succ n ih =>
      rw [pow_succ]
      linarith [hv n,mul_pos (hc n) (he (n+1))]
  intro a ha
  have hb (m n) : (E.P n).Tiny (a (m+n)) (ε n * (1/2:ℝ)^m) := by
    induction m generalizing n with
    | zero => simpa only [zero_add,pow_zero,mul_one] using ha n
    | succ m ih =>
      rw [show m+1+n = m+(n+1) by omega]
      have := he (n+1)
      have hl := ht n _ _ (by positivity) (ih (n+1))
      rw [Transfer.rr] at hl
      apply hl.mono
      rw [pow_succ,← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_right (hr n) (by positivity : 0 ≤ (1/2:ℝ)^m)]
  have hs (n) : ∃ b : Coeff A.R (E.L n),
      ∀ x : E.L n, HasSum (fun k => A.val (a k) x) (A.ev x b) := by
    have hu := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨t,ht⟩ := Piece.lift_series H (P := E.P n)
      (a := fun k => ρ A.R le_top (a (k+n))) (hu.mul_left (ε n)) (fun k => hb k n)
    refine ⟨t + ∑ i ∈ Finset.range n, ρ A.R le_top (a i),fun x => ?_⟩
    apply (hasSum_nat_add_iff' n).mp
    simp only [map_add,map_sum,A.res,Functions.val,add_sub_cancel_right]
    simpa only [A.res] using ht x
  choose b h using hs
  obtain ⟨s,h'⟩ := A.glue (U := ⊤) (f := fun x => ∑' k, A.val (a k) x) (by
    intro x _
    obtain ⟨n,hn⟩ := E.cover x
    exact ⟨_,le_top,hn,b n,fun y => (h n y).tsum_eq.symm⟩)
  refine ⟨s,fun x => ?_⟩
  obtain ⟨n,hn⟩ := E.cover x
  change HasSum (fun k => A.val (a k) x) (A.ev ⟨x,trivial⟩ s)
  rw [h']
  exact (h n ⟨x,hn⟩).summable.hasSum

end Tower

end Oka.Stein
