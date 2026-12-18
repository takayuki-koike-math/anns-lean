module

public import Oka.ComponentsFiltration

/-! The layers partition the analytic space. Each layer is locally closed, and the family is locally finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {P Q : Set Y} {I : Type}
variable (G : I → Set Y) (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))

theorem at_most_one (B : Functions Y) (E : Set Y) {m n : ℕ}
    (i : p ∈ layer G B E m) (j : p ∈ layer G B E n) : m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact (disjoint_left.mp (disjoint G h B E) i j).elim
  · exact h
  exact (disjoint_left.mp (disjoint G h B E) j i).elim

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (a : AnalyticSubset B E)
include b a l t

theorem unique_layer (hp : p ∈ E) : ∃! n, p ∈ layer G B E n := by
  obtain ⟨m,U,i,e⟩ := terminates G l t b a (isCompact_singleton (x := p))
  have d : ∃ n, p ∉ level G B E n :=
    ⟨m,fun k => disjoint_left.mp (e m le_rfl) k (i (mem_singleton p))⟩
  have k := Nat.find_spec d
  have u : Nat.find d ≠ 0 := fun h => k (h.symm ▸ (show p ∈ level G B E 0 from hp))
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero u
  rw [h] at k
  have v : p ∈ level G B E n := by_contra fun q =>
    (Nat.not_succ_le_self n) (h ▸ Nat.find_min' d q)
  exact ⟨n,⟨v,k⟩,fun _ h => at_most_one G B E h ⟨v,k⟩⟩

theorem locally_closed (n : ℕ) : IsLocallyClosed (layer G B E n) := by
  have c (m) := (level_analytic G l t b a m).closed
  exact ⟨_,_,(c (n+1)).isOpen_compl,c n,by ext y; exact and_comm⟩

theorem finite_layers : LocallyFinite (layer G B E) := by
  intro p
  obtain ⟨m,U,i,e⟩ := terminates G l t b a (isCompact_singleton (x := p))
  refine ⟨U,U.isOpen.mem_nhds (i (mem_singleton p)),(Set.finite_Iio m).subset ?_⟩
  rintro n ⟨y,k,u⟩
  exact lt_of_not_ge fun h => disjoint_left.mp (e n h) k.1 u

theorem stratifies (n : ℕ) (hp : p ∈ layer G B E n) :
    ∀ᶠ y in 𝓝 p, y ∈ level G B E n → ∀ i, y ∈ G i ↔ p ∈ G i :=
  relative G l t b (level_analytic G l t b a n) hp
end Oka.Grauert.Components
