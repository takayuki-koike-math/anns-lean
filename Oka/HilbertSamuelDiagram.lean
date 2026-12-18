module

public import Oka.HilbertSamuelDickson
public import Mathlib.Algebra.Order.Group.PiLex

/-! Counting terms of bounded total degree in a lower diagram with finitely many columns. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}

abbrev Term (d r : ℕ) := Fin r × (Fin d → ℕ)

def deg (t : Term d r) := ∑ j, t.2 j

def segment (d r n : ℕ) : Set (Term d r) := {t | deg t ≤ n}

theorem finite_segment (d r n : ℕ) : (segment d r n).Finite := by
  let u : (Fin d → Fin (n+1)) → (Fin d → ℕ) := fun a j => (a j).val
  apply (Set.finite_univ.prod (Set.finite_range u)).subset
  intro t ht
  have l (j : Fin d) : t.2 j ≤ n :=
    (Finset.single_le_sum (f := t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht
  exact ⟨Set.mem_univ _,fun j => ⟨t.2 j,Nat.lt_succ_of_le (l j)⟩,rfl⟩

def Down (D : Set (Term d r)) : Prop :=
  ∀ i, IsLowerSet {u | (i,u) ∈ D}

def terms (D : Set (Term d r)) (n : ℕ) := D ∩ segment d r n

theorem terms_finite (D : Set (Term d r)) (n : ℕ) :
    (terms D n).Finite :=
  (finite_segment d r n).subset inter_subset_right

def count (D : Set (Term d r)) (n : ℕ) : ℕ := (terms D n).ncard

theorem count_le {D E : Set (Term d r)} (h : D ⊆ E) :
    count D ≤ count E :=
  fun n => Set.ncard_le_ncard (inter_subset_inter h (Set.Subset.refl _)) (terms_finite _ n)

def Realized (d r : ℕ) (b : ℕ → ℕ) : Prop :=
  ∃ D : Set (Term d r), Down D ∧ count D = b
end Oka.Grauert.HilbertSamuel
