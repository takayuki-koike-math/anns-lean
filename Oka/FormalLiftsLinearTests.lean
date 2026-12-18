module

public import Oka.AdicRank

/-! Finite codimension detected by a directed system of linear tests with finite-dimensional targets. The ambient vector space can be infinite dimensional. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000


namespace Tests

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {P L : Submodule ℂ V}
abbrev count (K : Submodule ℂ V) := Module.finrank ℂ (V ⧸ K)

theorem compare (h : P ≤ L) [FiniteDimensional ℂ (V ⧸ P)] : count L ≤ count P :=
  LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective h)

theorem equal (h : P ≤ L) [FiniteDimensional ℂ (V ⧸ P)]
    (k : count P ≤ count L) : P = L := by
  have := Module.Finite.of_surjective _ (Submodule.factor_surjective h)
  have e := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm k (compare h))).mpr
    (Submodule.factor_surjective h)
  refine le_antisymm h (fun x hx => ?_)
  rw [← Submodule.Quotient.mk_eq_zero]
  apply e
  rw [map_zero,← Submodule.mkQ_apply,Submodule.factor_mk,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hx

variable {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
variable (K : J → Submodule ℂ V) (a : Antitone K)
variable (f : ∀ j, FiniteDimensional ℂ (V ⧸ K j))
variable (t : ∀ v : V, v ∈ P ↔ ∀ j, v ∈ K j)
include t

omit [IsDirectedOrder J] [Nonempty J] [Preorder J] in
theorem contains (j : J) : P ≤ K j := fun v hv => (t v).mp hv j

include a f

theorem maximal (h : BddAbove (Set.range (fun j => count (K j)))) :
    ∃ i, K i = P := by
  obtain ⟨i,e⟩ := Nat.sSup_mem (range_nonempty _) h
  refine ⟨i,le_antisymm ?_ (contains K t i)⟩
  intro v hv
  apply (t v).mpr
  intro j
  obtain ⟨k,hk,lk⟩ := exists_ge_ge i j
  have le : count (K k) ≤ count (K i) := by
    exact le_trans (le_csSup h (mem_range_self k)) e.ge
  have := f k
  exact a lk (show v ∈ K k by rw [equal (a hk) le]; exact hv)

theorem bounded (n : ℕ) :
    FiniteDimensional ℂ (V ⧸ P) ∧ count P ≤ n ↔ ∀ j, count (K j) ≤ n := by
  refine ⟨fun ⟨_,d⟩ j => (compare (contains K t j)).trans d,fun h => ?_⟩
  obtain ⟨i,hi⟩ := maximal K a f t ⟨n,forall_mem_range.mpr h⟩
  rw [← hi]
  exact ⟨f i,h i⟩

theorem sufficient :
    FiniteDimensional ℂ (V ⧸ P) ↔ ∃ i, K i ≤ P := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := maximal K a f t ⟨count P,forall_mem_range.mpr
      (fun j => compare (contains K t j))⟩
    exact ⟨i,e.le⟩
  · rintro ⟨i,e⟩
    have := f i
    exact Module.Finite.of_surjective _ (Submodule.factor_surjective e)
end Tests
end Oka.Grauert.FormalLifts
