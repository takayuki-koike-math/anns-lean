module

public import ANNSUedaBridge.ClosedSteinApply

/-! # ANNS IV.2.17. Unconditional surjectivity for the intrinsic completion map -/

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

open Model

def OntoNear (J : DefiningIdeal R) (C : Set R.space) : Prop :=
  ∀ (x : R.space) (B : Opens R.space), x ∈ B →
    ∃ A : Opens R.space, x ∈ A ∧ A ≤ B ∧ Surjective (restrictAnalytic J C A)

theorem OntoNear.convert {C : Set R.space} (h : OntoNear J C)
    (u : Finer J D) (v : Finer D J) : OntoNear D C := by
  intro x B b
  obtain ⟨A,a,i,k⟩ := h x B b
  refine ⟨A,a,i,?_⟩
  have e : ⇑(restrictAnalytic D C A) =
      (compareSec u v (onCenter C A)) ∘ (restrictAnalytic J C A) := by
    funext s
    exact (convert_open u (U:=onCenter C A) (B:=A) (fun p => p.property) s).symm
  rw [e]
  exact (compareSec u v _).surjective.comp k

theorem OntoNear.entry_onto (h : OntoNear J J.support) (p : J.base) :
    Surjective (entry J p) := by
  intro z
  obtain ⟨V,hp,t,rfl⟩ := (presheaf J J.support).exists_germ_eq z
  obtain ⟨B,rfl⟩ := J.pre_surjective V
  obtain ⟨A,a,i,k⟩ := h p.val B hp
  let j := onCenterMap J.support (homOfLE i)
  obtain ⟨f,hf⟩ := k ((presheaf J J.support).map j.op t)
  refine ⟨germAt R (U:=A) (x:=p.val) a f,?_⟩
  rw [entry_germ J p a,hf]
  exact (presheaf J J.support).germ_res_apply j p a t

theorem onto_inherited (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule) :
    OntoNear (inherited J) (inherited J).support := by
  intro p W hp
  obtain ⟨B,rfl⟩ := J.pre_surjective W
  obtain ⟨D,hD,r,s,g⟩ := J.finite_iff.mp hj (show J.base from p).val
  obtain ⟨A,hA,i,t⟩ := common_stein h (show J.base from p).val (D ⊓ B) ⟨hD,hp⟩
  have q : A ≤ D := i.trans inf_le_left
  have b : A ≤ B := i.trans inf_le_right
  exact ⟨J.pre A,hA,(fun _ y => b y),
    expand_surjective h hj (gen_cut (J:=J) (B:=D) (s:=s) g q) t⟩

theorem onto_intrinsic (h : Intrinsic.IsFormal R) (hj : LocallyFinitelyGenerated J.asModule) :
    OntoNear (Intrinsic.ideal J.object) (Intrinsic.ideal J.object).support := by
  have t := (onto_inherited h hj).convert (finer_inherited J) (finer_intrinsic h hj)
  rwa [inherited_support,← Intrinsic.support J.object] at t

theorem intrinsic_entry_surjective (h : Intrinsic.IsFormal R)
    (hj : LocallyFinitelyGenerated J.asModule) (p : (Intrinsic.ideal J.object).base) :
    Surjective (entry (Intrinsic.ideal J.object) p) :=
  (onto_intrinsic h hj).entry_onto p


end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
