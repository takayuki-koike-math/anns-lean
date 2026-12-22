module

public import ANNSUedaBridge.AdicMapJet

/-! # ANNS IV.2.22–24. Canonical identification with a complete target -/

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

open scoped Classical
namespace FormalPrinciple.Change.Tower.DenseMap
variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {D : Ideal B}
    {g : A →+* B} (e : DenseMap I D g)
include e

def onLimit : Limit I →+* Limit D where
  toFun t := ⟨fun n => e.jet n (level I n t),fun _ m h =>
    (e.commutes h _).trans (congrArg (e.jet m) (compat t h))⟩
  map_zero' := ext fun n => map_zero (e.jet n)
  map_one' := ext fun n => map_one (e.jet n)
  map_mul' x y := ext fun n => map_mul (e.jet n) (level I n x) (level I n y)
  map_add' x y := ext fun n => map_add (e.jet n) (level I n x) (level I n y)

theorem at_level (t : Limit I) (n : ℕ) :
    level D n (e.onLimit t) = e.jet n (level I n t) := rfl

theorem bijective : Bijective e.onLimit := by
  constructor
  · intro x y h
    exact ext fun n => e.jet_injective n (congrArg (level D n) h)
  intro t
  choose s hs using fun n => e.jet_surjective n (level D n t)
  have v (n m : ℕ) (h : m ≤ n) : lower I h (s n) = s m := by
    apply e.jet_injective m
    rw [← e.commutes,hs,hs,compat]
  exact ⟨⟨s,v⟩,ext hs⟩

def limitEquiv : Limit I ≃+* Limit D := RingEquiv.ofBijective e.onLimit e.bijective

variable [IsAdicComplete D B]

def completion : Limit I ≃+* B :=
  e.limitEquiv.trans (ofEquiv D).symm

theorem of_completion (t : Limit I) : of D (e.completion t) = e.onLimit t :=
  (ofEquiv D).apply_symm_apply _

theorem finite (t : Limit I) (n : ℕ) :
    take D n (e.completion t) = e.jetEquiv n (level I n t) :=
  congrArg (level D n) (e.of_completion t)

theorem completion_of (a : A) : e.completion (of I a) = g a := by
  apply separated D
  rw [e.of_completion]
  exact ext fun n => e.jet_take n a

end FormalPrinciple.Change.Tower.DenseMap
end
end ANNS.ChapterIV.JetTopology
