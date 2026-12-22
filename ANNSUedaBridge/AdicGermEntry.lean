module

public import ANNSUedaBridge.AdicStalkPoint

/-! # ANNS IV.2.20. Restriction of analytic germs to the completed sheaf for any specified ideal and center -/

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
namespace Model


variable {B D' : Opens R.space}

def onCenter (C : Set R.space) (B : Opens R.space) : Opens C :=
  ⟨Subtype.val ⁻¹' (B : Set R.space),B.isOpen.preimage continuous_subtypeVal⟩

def restrictAnalytic (J : DefiningIdeal R) (C : Set R.space) (B : Opens R.space) :
    Ringed.Sections R.space B →+* Sec J (onCenter C B) :=
  fromOpen J (fun p => p.property)

def onCenterMap (C : Set R.space) (i : D' ⟶ B) : onCenter C D' ⟶ onCenter C B :=
  homOfLE (fun _ h => i.le h)

theorem restrictAnalytic_map (J : DefiningIdeal R) (C : Set R.space)
    (i : D' ⟶ B) (s : Ringed.Sections R.space B) :
    restrictAnalytic J C D' (R.space.presheaf.map i.op s) =
      restrict J (onCenterMap C i) (restrictAnalytic J C B s) := by
  apply Subtype.ext
  funext p
  exact congrArg (Tower.of _) (germAt_res (R:=R) i.le (x:=p.val.val) p.property s)

def entryEval (J : DefiningIdeal R) (p : C) :
    Evaluation R.space.presheaf p.val ((presheaf J C).stalk p) where
  read B h := ((presheaf J C).germ (onCenter C B) p h).hom.comp (restrictAnalytic J C B)
  comp := by
    intro B V i h s
    change (presheaf J C).germ (onCenter C V) p h
      (restrictAnalytic J C V (R.space.presheaf.map i.op s)) = _
    rw [restrictAnalytic_map]
    exact (presheaf J C).germ_res_apply (onCenterMap C i) p h (restrictAnalytic J C B s)

def entry (J : DefiningIdeal R) (p : C) :
    LocalRing R p.val →+* (presheaf J C).stalk p := (entryEval J p).hom

theorem entry_germ (J : DefiningIdeal R) (p : C) (h : p.val ∈ B)
    (s : Ringed.Sections R.space B) :
    entry J p (germAt R h s) =
      (presheaf J C).germ (onCenter C B) p h (restrictAnalytic J C B s) :=
  (entryEval J p).formula h s

theorem value_entry (J : DefiningIdeal R) (p : C) (a : LocalRing R p.val) :
    (value J p).hom (entry J p a) = Tower.of (J.atPoint p.val) a := by
  obtain ⟨B,h,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  rw [show _ = _ from entry_germ J p h s,value_germ]
  rfl

theorem finite_surjective (J : DefiningIdeal R) (p : C) (n : ℕ) :
    Surjective ((level (J.atPoint p.val) n).comp (value J p).hom) := by
  intro a
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨entry J p s,?_⟩
  rw [RingHom.comp_apply,value_entry]
  rfl

theorem injective_of_separated (J : DefiningIdeal R) (p : C)
    (h : Injective (Tower.of (J.atPoint p.val))) : Injective (entry J p) := by
  intro a b e
  apply h
  rw [← value_entry J p,← value_entry J p,e]

end Model
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
