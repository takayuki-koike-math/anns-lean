module

public import ANNSUedaBridge.FiniteJetStalkCone

/-! # ANNS IV.2.4. Reading a cone of finite germs as an adic expansion -/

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
namespace JetStage


open CategoryTheory.Limits

open TopCat.Presheaf

variable {p : C} (s : Cone (finiteStalks J p))

def readAt (n : ℕ) : s.pt →+* Jet (J.atPoint p.val) n :=
  (stalkEquiv J n p).toRingHom.comp (s.π.app (op n)).hom

theorem readAt_compatible (h : m ≤ n) (x : s.pt) :
    lower _ h (readAt s n x) = readAt s m x :=
  (transition_value J h p ((s.π.app (op n)) x)).symm.trans
    (congrArg (fun f : s.pt ⟶ (finiteStalks J p).obj (op m) => stalkEquiv J m p (f x))
      (s.w (homOfLE h).op))

def completeReading : s.pt →+* Tower.Limit (J.atPoint p.val) where
  toFun a := ⟨fun n => readAt s n a,fun _ _ h => readAt_compatible s h a⟩
  map_zero' := Tower.ext fun n => map_zero (readAt s n)
  map_one' := Tower.ext fun n => map_one (readAt s n)
  map_mul' a b := Tower.ext fun n => map_mul (readAt s n) a b
  map_add' a b := Tower.ext fun n => map_add (readAt s n) a b

theorem read_component (n : ℕ) (a : s.pt) :
    evaluation J n p (completeReading s a) = s.π.app (op n) a :=
  (stalkEquiv J n p).symm_apply_apply _

theorem complete_unique (f : s.pt ⟶ (ringCone J p).pt)
    (w : ∀ n, f ≫ (ringCone J p).π.app n = s.π.app n) :
    f = CommRingCat.ofHom (completeReading s) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  refine Tower.ext ?_
  intro n
  exact (read_evaluation J n p (f a)).symm.trans
    (congrArg (fun k : s.pt ⟶ (finiteStalks J p).obj (op n) => stalkEquiv J n p (k a)) (w (op n)))

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
