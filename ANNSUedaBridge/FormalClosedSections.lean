module

public import ANNSUedaBridge.FormalClosedCofinal

/-! # ANNS IV.2.17. Recovering the canonical comparison from sections on ambient opens -/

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

open Model

def CompleteOn (J : DefiningIdeal R) (C : Set R.space) : Prop :=
  ∀ B : Opens R.space, Bijective (restrictAnalytic J C B)

theorem CompleteOn.convert {C : Set R.space} (h : CompleteOn J C)
    (u : Finer J D) (v : Finer D J) : CompleteOn D C := by
  intro B
  have e : ⇑(restrictAnalytic D C B) =
      (compareSec u v (onCenter C B)) ∘ (restrictAnalytic J C B) := by
    funext s
    exact (convert_open u (U:=onCenter C B) (B:=B) (fun p => p.property) s).symm
  rw [e]
  exact (compareSec u v _).bijective.comp (h B)

theorem CompleteOn.surjective (h : CompleteOn J J.support) (p : J.base) :
    Surjective (entry J p) := by
  intro z
  obtain ⟨V,hp,t,rfl⟩ := (presheaf J J.support).exists_germ_eq z
  obtain ⟨B,rfl⟩ := J.pre_surjective V
  obtain ⟨s,rfl⟩ := (h B).2 t
  exact ⟨germAt R (U:=B) (x:=p.val) hp s,entry_germ J p hp s⟩

theorem CompleteOn.injective (h : CompleteOn J J.support) (p : J.base) :
    Injective (entry J p) := by
  intro a b e
  obtain ⟨B,hb,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  obtain ⟨A,ha,t,rfl⟩ := R.space.presheaf.exists_germ_eq b
  change entry J p (germAt R hb s) = entry J p (germAt R ha t) at e
  rw [entry_germ J p hb,entry_germ J p ha] at e
  obtain ⟨V,hv,i,j,r⟩ := (presheaf J J.support).germ_eq p hb ha _ _ e
  obtain ⟨W,rfl⟩ := J.pre_surjective V
  let L := W ⊓ B ⊓ A
  let a : L ⟶ B := homOfLE (inf_le_left.trans inf_le_right)
  let b : L ⟶ A := homOfLE inf_le_right
  let l : onCenter J.support L ⟶ J.pre W := homOfLE (fun _ y => y.1.1)
  apply R.space.presheaf.germ_ext L ⟨⟨hv,hb⟩,ha⟩ a b
  apply (h L).1
  rw [restrictAnalytic_map,restrictAnalytic_map]
  exact congrArg ((presheaf J J.support).map l.op) r

theorem CompleteOn.complete (h : CompleteOn J J.support) (hs : J.support = Set.univ) :
    IsIso (FormalSpace.inclusionMap J) :=
  (FormalSpace.isIso_criterion J hs).mpr (fun p => ⟨h.injective p,h.surjective p⟩)

theorem formal_of_sections (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule)
    (hc : CompleteOn (inherited J) (inherited J).support) : Intrinsic.IsFormal J.object := by
  rw [inherited_support] at hc
  have t := hc.convert (finer_inherited J) (finer_intrinsic h hj)
  rw [← Intrinsic.support J.object] at t
  exact ⟨finite h hj,t.complete (Intrinsic.support J.object)⟩

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
