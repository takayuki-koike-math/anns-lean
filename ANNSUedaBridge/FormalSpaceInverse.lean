module

public import ANNSUedaBridge.FormalSpaceJets

/-! # ANNS IV.2.18. A common open set on which all finite reductions are invertible -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

theorem unit_sections (s : JetStage.Sec J n A)
    (e : ∀ q : A, IsUnit (s.val q)) : IsUnit s := by
  let Z := definition_3_89 J.base (JetStage.sheaf J n J.support)
  refine RingedSpace.isUnit_of_isUnit_germ (X:=Z) A s ?_
  intro q h
  have u : IsUnit (stalkEquiv J n q ((JetStage.presheaf J n J.support).germ A q h s)) := by
    exact (value_germ J n q h s).symm ▸ e ⟨q,h⟩
  have v := u.map (stalkEquiv J n q).symm
  rw [RingEquiv.symm_apply_apply] at v
  exact v

theorem unit_truncation (s : Model.Sec J A)
    (e : IsUnit (truncate J 0 A s)) (n : ℕ) :
    IsUnit (truncate J n A s) := by
  apply unit_sections
  intro q
  refine unit_up J q.val (Nat.zero_le n) _ ?_
  change IsUnit (lower _ _ (level _ n (s.val q)))
  rw [compat]
  exact e.map (pointRead J 0 q.val q.property)

theorem inverse_truncations (s : Model.Sec J A)
    (e : IsUnit (truncate J 0 A s)) :
    ∃ a : ∀ n, JetStage.Sec J n A,
    (∀ n, truncate J n A s * a n = 1) ∧
      ∀ n m (h : m ≤ n), recut J h A (a n) = a m := by
  choose a b using fun n => (unit_truncation s e n).exists_right_inv
  refine ⟨a,b,?_⟩
  intro n m h
  have u := congrArg (recut J h A) (b n)
  rw [map_mul,recut_truncate,map_one] at u
  exact (unit_truncation s e m).mul_left_cancel (u.trans (b m).symm)

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
