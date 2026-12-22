module

public import ANNSUedaBridge.FormalAdicKernel
public import ANNSUedaBridge.FormalAdicPush
public import ANNSUedaBridge.FormalSpaceCofinal

/-! # ANNS IV.2.18. From the completion of sections on a fixed open set to sections of the formal space -/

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

open Tower
namespace FormalSpace
open JetStage

namespace OpenTower

variable (J) (B)

/-- Germs send the ideal of sections into the stalk ideal. -/
theorem respects {x : R.space} (h : x ∈ B) :
    J.onOpen B ≤ (J.atPoint x).comap (germAt R h) :=
  fun _ hx => J.germ_mem h hx

def evaluate (q : J.pre B) : Limit (J.onOpen B) →+* Model.Fiber J q.val :=
  pushLimit (respects J B (x:=q.val.val) q.property)

theorem evaluate_lift (q : J.pre B) (z : Limit (J.onOpen B))
    {a : Ringed.Sections R.space B} (h : Tower.take _ n a = level _ n z) :
    level _ n (evaluate J B q z) = Tower.take _ n (germAt R q.property a) := by
  rw [evaluate,push_level,← h,push_take]
  rfl

theorem regular (z : Limit (J.onOpen B)) :
    Model.Regular J (U:=J.pre B) (fun q => evaluate J B q z) := by
  intro q n
  obtain ⟨a,e⟩ := Ideal.Quotient.mk_surjective (level _ n z)
  refine ⟨B,a,q.property,?_⟩
  exact Eventually.of_forall fun y hy _ => evaluate_lift J B ⟨y,hy⟩ z e

/-- This maps a compatible tower over a single open B to an actual section.
It does not require B to be Stein. -/
def realize : Limit (J.onOpen B) →+* Model.Sec J (J.pre B) where
  toFun z := ⟨fun q => evaluate J B q z, regular J B z⟩
  map_one' := Subtype.ext (funext fun q => map_one (evaluate J B q))
  map_zero' := Subtype.ext (funext fun q => map_zero (evaluate J B q))
  map_add' s t := Subtype.ext (funext fun q => map_add (evaluate J B q) s t)
  map_mul' s t := Subtype.ext (funext fun q => map_mul (evaluate J B q) s t)

theorem realize_of (a : Ringed.Sections R.space B) :
    realize J B (Tower.of _ a) = Model.restrictAnalytic J J.support B a :=
  Subtype.ext (funext fun q => push_of (respects J B (x:=q.val.val) q.property) a)

theorem realize_project (z : Limit (J.onOpen B)) {a : Ringed.Sections R.space B}
    (h : Tower.take _ n a = level _ n z) :
    project J n (J.pre B) (realize J B z) = (thick J n).restriction B a := by
  rw [← project_analytic]
  apply congrArg (quotientSections J n _)
  apply Subtype.ext
  funext q
  exact evaluate_lift J B ⟨center J n q.val,q.property⟩ z h

theorem germ_realize {p : J.base} (hp : p.val ∈ B) (a : Ringed.Sections R.space B) :
    (Model.presheaf J J.support).germ (J.pre B) p hp (realize J B (Tower.of _ a)) =
      Model.entry J p (germAt R hp a) := by
  rw [realize_of]
  exact (Model.entry_germ J p hp a).symm

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
