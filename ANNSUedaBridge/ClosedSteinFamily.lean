module

public import ANNSUedaBridge.ClosedSteinVertical

/-! # ANNS IV.2.17. Recovering a section of the completed structure sheaf -/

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

open Tower

theorem values_iff (J : DefiningIdeal R) (n : ℕ) (B : Opens R.space)
    (t : formal J B) (z : Coherence.Sec (closedModule (thick J n)) B) :
    JetStage.truncate J n (J.pre B) t = values J n B z ↔ jet J n B t = z := by
  let e := quotientSections J n ((thick J n).pre B)
  change _ ↔ e (FormalSpace.cut J n (J.pre B) t) = z
  have aux (y) : e y = z ↔ y = e.symm z := by
    rw [← e.symm.injective.eq_iff,e.symm_apply_apply]
  rw [aux]
  constructor
  · intro v
    apply Subtype.ext
    funext q
    let p : J.base := ⟨q.val.val,(thick_support J n).le q.val.property⟩
    exact congrFun (congrArg Subtype.val v) ⟨p,q.property⟩
  intro v
  apply Subtype.ext
  funext p
  exact congrFun (congrArg Subtype.val v) ⟨centerPoint J n p.val,p.property⟩

theorem pack_values (J : DefiningIdeal R) (B : Opens R.space)
    (v : ∀ n, JetStage.Sec J n (J.pre B))
    (e : ∀ {m n} (d : m ≤ n), recut J d (J.pre B) (v n) = v m) :
    ∃ t : formal J B, ∀ n, JetStage.truncate J n (J.pre B) t = v n := by
  let f : Model.Family J (J.pre B) := fun p =>
    ⟨fun n => (v n).val p,fun _ _ d => congrFun (congrArg Subtype.val (e d)) p⟩
  have g : Model.Regular J f := fun p n => (v n).property p
  exact ⟨⟨f,g⟩,fun _ => rfl⟩

theorem compose_sections (a : ∀ n, sectionAt R n B)
    (e : ∀ {m n} (d : m ≤ n), (vertical R d).val.app (op B) (a n) = a m) :
    ∃ t : formal (Intrinsic.ideal R) B, ∀ n, jet (Intrinsic.ideal R) n B t = a n := by
  let I := Intrinsic.ideal R
  obtain ⟨t,k⟩ := pack_values I B (fun n => values I n B (a n)) fun {m n} d =>
    (vertical_values (B:=B) d (a n)).trans (congrArg (values I m B) (e d))
  exact ⟨t,fun n => (values_iff I n B t (a n)).mp (k n)⟩


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
