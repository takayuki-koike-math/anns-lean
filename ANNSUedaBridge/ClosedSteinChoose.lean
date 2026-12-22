module

public import ANNSUedaBridge.ClosedSteinStep

/-! # ANNS IV.2.17. Passing from successive lifts to a family compatible with all lower orders -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem dependent_sequence {X : ℕ → Type} (P : ∀ n, X n → Prop)
    (v : ∀ {m n}, m ≤ n → X n → X m)
    (id : ∀ n z, v (le_refl n) z = z)
    (trans : ∀ {k m n} (d : k ≤ m) (e : m ≤ n) z, v d (v e z) = v (d.trans e) z)
    (start : ∃ z, P 0 z)
    (step : ∀ n z, P n z → ∃ y, P (n+1) y ∧ v (Nat.le_succ n) y = z) :
    ∃ a : ∀ n, X n, (∀ n, P n (a n)) ∧ ∀ {m n} (d : m ≤ n), v d (a n) = a m := by
  let F (n : ℕ) := {z : X n // P n z}
  obtain ⟨z,hz⟩ := start
  have H (n : ℕ) (x : F n) : ∃ y : F (n+1), v (Nat.le_succ n) y.val = x.val := by
    obtain ⟨u,hu,e⟩ := step n x.val x.property
    exact ⟨⟨u,hu⟩,e⟩
  let a : ∀ n, F n := Nat.rec (motive:=F) ⟨z,hz⟩ fun n x => (H n x).choose
  have adj (n) : v (Nat.le_succ n) (a (n+1)).val = (a n).val := (H n (a n)).choose_spec
  refine ⟨fun n => (a n).val,fun n => (a n).property,?_⟩
  intro m n d
  induction d with
  | refl => exact id m _
  | @step n d ih =>
    exact (trans d (Nat.le_succ n) (a (n+1)).val).symm.trans
      ((congrArg (v d) (adj n)).trans ih)

theorem choose_sections (X : ℕ → Sh R) (B : Opens R.space)
    (P : ∀ n, Coherence.Sec (X n) B → Prop)
    (v : ∀ {m n : ℕ}, m ≤ n → (X n ⟶ X m))
    (id : ∀ n, v (le_refl n) = 𝟙 _)
    (trans : ∀ {k m n} (d : k ≤ m) (e : m ≤ n), v e ≫ v d = v (d.trans e))
    (start : ∃ z, P 0 z)
    (step : ∀ n z, P n z → ∃ y, P (n+1) y ∧ (v (Nat.le_succ n)).val.app (op B) y = z) :
    ∃ a : ∀ n, Coherence.Sec (X n) B, (∀ n, P n (a n)) ∧
      ∀ {m n} (d : m ≤ n), (v d).val.app (op B) (a n) = a m := by
  refine dependent_sequence (X:=fun n => Coherence.Sec (X n) B) P
    (fun {_ _} d z => (v d).val.app (op B) z) ?_ ?_ start step
  · intro n z
    rw [id]
    rfl
  intro k m n d e z
  exact apply_comp (v e) (v d) (v (d.trans e)) (trans d e) B z


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
