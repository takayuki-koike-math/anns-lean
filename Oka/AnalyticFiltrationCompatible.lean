module

public import Oka.AnalyticFiltrationTracking

/-! A smooth filtration in which each previously encountered component meets a later layer in a clopen subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

theorem General.compatible (s : General X R) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)), P.Compatible ∧
      ∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z := by
  obtain ⟨P,A,k,t⟩ := s.track (D := through X) (fun _ h => through_stratified h)
  refine ⟨P,A,?_,k⟩
  intro m n u E p x b w
  filter_upwards [t m n u x b] with y l j
  have a : E ∈ through X (P.level m) y := (l j).symm ▸ (show E ∈ through X (P.level m) x from ⟨p,w⟩)
  exact a.2

theorem General.compatible_adapt (s : General X R) (v : Stratified X H) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)),
      P.Compatible ∧ P.Adapted H ∧ (∀ n, (A n).Regular) ∧
      ∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z := by
  obtain ⟨P,A,t,k⟩ := ((s.and (general_regular X)).and (general_constant v)).compatible
  exact ⟨P,A,t,fun n => (A n).locally (fun z u => (k n z u).2),
    fun n => (A n).regular_iff.mpr (fun z u => (k n z u).1.2),fun n z u => (k n z u).1.1⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
