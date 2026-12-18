module

public import Oka.HilbertSamuelLimit

/-! A finite initial test for termwise domination by an arbitrary sequence, uniform in all diagrams of fixed shape. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}

theorem finite_test (d r : ℕ) (b : ℕ → ℕ) :
    ∃ n : ℕ, ∀ c, Realized d r c → ((∀ k ≤ n, c k ≤ b k) ↔ c ≤ b) := by
  suffices ∃ n : ℕ, ∀ D : Set (Term d r), Down D →
      (∀ k ≤ n, count D k ≤ b k) → count D ≤ b by
    obtain ⟨n,h⟩ := this
    exact ⟨n,fun _ ⟨D,t,e⟩ => e ▸ (show (∀ k ≤ n, count D k ≤ b k) ↔ count D ≤ b
      from ⟨h D t,fun a k _ => a k⟩)⟩
  by_contra! bad
  choose D t a l using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have g : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have e : count (limitSet U D) ≤ b := by
    intro k
    obtain ⟨i,v,w⟩ := ((limit_truncation U D t k).and ((eventually_ge_atTop k).filter_mono g)).exists
    exact v ▸ a i k w
  obtain ⟨i,v⟩ := (limit_dominates U D t).exists
  exact l i ((count_le v).trans e)
end Oka.Grauert.HilbertSamuel
