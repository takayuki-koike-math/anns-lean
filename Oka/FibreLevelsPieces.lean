module

public import Oka.DimensionVectorTotal
public import Oka.ComponentsUnion

/-! The partition by the entire dimension sequence is locally finite and consists of differences of analytic subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}
variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)

def piece (h : Y → ℕ → ℕ) (v : ℕ → ℕ) : Set Y := {y | h y = v}

theorem locally_finite (e : ∀ y, ∃ m, Ends (h y) m)
    (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y) : LocallyFinite (piece h) := by
  intro p
  refine ⟨{y | h y ≤ h p},t p,(e p).choose_spec.finite.subset ?_⟩
  rintro v ⟨y,hy,hp⟩
  exact (show h y = v from hy) ▸ (show h y ≤ h p from hp)

omit [TopologicalSpace Y] in
theorem diff (h : Y → ℕ → ℕ) (v : ℕ → ℕ) :
    piece h v = {y | v ≤ h y} \ {y | v < h y} := by
  ext y
  change h y = v ↔ v ≤ h y ∧ ¬ v < h y
  exact ⟨fun hv => by rw [show v = h y from Eq.symm hv]; exact ⟨le_rfl,lt_irrefl _⟩,
    fun hv => (hv.1.eq_or_lt.resolve_right hv.2).symm⟩

include j e t

theorem lower (v : ℕ → ℕ) : AnalyticSubset B {y | v ≤ h y} :=
  analytic j e t (fun _ _ k l => (show v ≤ _ from l).trans k)

theorem strict (v : ℕ → ℕ) : AnalyticSubset B {y | v < h y} :=
  analytic j e t (fun _ _ k l => lt_of_lt_of_le l k)

theorem locally_closed (v : ℕ → ℕ) : IsLocallyClosed (piece h v) := by
  rw [diff]
  exact ⟨_,_,(strict j e t v).closed.isOpen_compl,(lower j e t v).closed,
    by ext y; exact and_comm⟩

theorem closure_le (v : ℕ → ℕ) : closure (piece h v) ⊆ {y | v ≤ h y} := by
  rw [diff]
  exact closure_minimal sdiff_subset (lower j e t v).closed
end Oka.Grauert.FibreLevels
