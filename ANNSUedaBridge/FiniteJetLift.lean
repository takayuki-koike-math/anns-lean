module

public import ANNSUedaBridge.FiniteJetCone

/-! # ANNS IV.2.21–22. The unique compatible section induced by a cone -/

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

variable (s : Cone (diagram J C))

def atOrder (n : ℕ) (U : Opens C) :
    s.pt.obj.obj (op U) →+* Sec J n U := ((s.π.app (op n)).hom.app (op U)).hom

theorem atOrder_compatible (h : m ≤ n) (a : s.pt.obj.obj (op U)) :
    recut J h U (atOrder s n U a) = atOrder s m U a :=
  congrArg (fun i : s.pt ⟶ (diagram J C).obj (op m) => i.hom.app (op U) a)
    (s.w (homOfLE h).op)

def asFamily (a : s.pt.obj.obj (op U)) : Model.Family J U := fun p =>
  ⟨fun n => (atOrder s n U a).val p,fun _ _ h =>
    congrArg (fun v : Sec J _ U => v.val p) (atOrder_compatible s h a)⟩

theorem family_regular (a : s.pt.obj.obj (op U)) :
    Model.Regular J (U:=U) (asFamily s a) :=
  fun p n => (atOrder s n U a).property p

theorem jointly_injective (a b : Model.Sec J U)
    (h : ∀ n,truncate J n U a = truncate J n U b) : a = b := by
  apply Subtype.ext
  funext p
  exact Tower.ext fun n => congrArg (fun v : Sec J n U => v.val p) (h n)

def liftRing (U : Opens C) : s.pt.obj.obj (op U) →+* Model.Sec J U where
  toFun a := ⟨asFamily s a,family_regular s a⟩
  map_zero' := jointly_injective _ _ fun n => map_zero (atOrder s n U)
  map_one' := jointly_injective _ _ fun n => map_one (atOrder s n U)
  map_add' a b := jointly_injective _ _ fun n => map_add (atOrder s n U) a b
  map_mul' a b := jointly_injective _ _ fun n => map_mul (atOrder s n U) a b

theorem at_lift (n : ℕ) (a : s.pt.obj.obj (op U)) :
    truncate J n U (liftRing s U a) = atOrder s n U a := rfl

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
