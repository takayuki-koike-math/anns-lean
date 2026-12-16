module

public import ANNS.ChapterII.CompactLerayNeighborhoods
public import Mathlib.Topology.MetricSpace.Thickening

/-! # ANNS II.3.118. Nested finite Leray covers in a countable neighborhood basis -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

theorem smaller_le {P Q : Stage Z F} (h : Smaller Q P) : Q.area ≤ P.area :=
  fun _ hx ↦ h.2.1 (subset_closure hx)

theorem sequence_of_basis [T2Space X] [LocallyCompactSpace X]
    (hZ : IsCompact Z) (h : definition_3_111 Z F) (W : ℕ → Opens X)
    (hw : ∀ n, Z ⊆ (W n : Set X))
    (hc : ∀ U : Opens X, Z ⊆ (U : Set X) → ∃ n, W n ≤ U) :
    ∃ P : ℕ → Stage Z F, Antitone (fun n ↦ (P n).area) ∧
      (∀ n, Smaller (P (n+1)) (P n)) ∧
      ∀ U : Opens X, Z ⊆ (U : Set X) → ∃ n, (P n).area ≤ U := by
  classical
  choose f hf hf' using fun (n : ℕ) (P : Stage Z F) ↦ smaller_stage hZ h P (W n) (hw n)
  let P : ℕ → Stage Z F := Nat.rec (start h).some f
  have hs (n : ℕ) : Smaller (P (n+1)) (P n) := hf n (P n)
  refine ⟨P,antitone_nat_of_succ_le (fun n ↦ smaller_le (hs n)),hs,?_⟩
  intro U hu
  obtain ⟨n,hn⟩ := hc U hu
  exact ⟨n+1,(hf' n (P n)).trans hn⟩

theorem remark_3_118 [MetrizableSpace X] [LocallyCompactSpace X]
    (hZ : IsCompact Z) (h : definition_3_111 Z F) :
    ∃ P : ℕ → Stage Z F, Antitone (fun n ↦ (P n).area) ∧
      (∀ n, Smaller (P (n+1)) (P n)) ∧
      ∀ U : Opens X, Z ⊆ (U : Set X) → ∃ n, (P n).area ≤ U := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let W : ℕ → Opens X := fun n ↦ ⟨Metric.thickening (1 / ((n:ℝ)+1)) Z,
    Metric.isOpen_thickening⟩
  apply sequence_of_basis hZ h W (fun n ↦ Metric.self_subset_thickening (by positivity) _)
  intro U hu
  obtain ⟨δ,hδ,hs⟩ := hZ.exists_thickening_subset_open U.isOpen hu
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  exact ⟨n,(Metric.thickening_mono hn.le Z).trans hs⟩

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
