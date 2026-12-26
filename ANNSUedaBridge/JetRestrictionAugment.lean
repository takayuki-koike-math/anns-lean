module

public import ANNSUedaBridge.JetFiniteIntrinsic
public import ANNSUedaBridge.CechFinal
public import ANNS.ChapterII.CompactFrechetScalar
public import ANNS.ChapterIII.CoherentSectionTopology

/-! # ANNS IV.2.27, IV.2.30. Adding open sets away from the support to a Čech family -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


section Extra
variable {F : AbSheaf X} (U : ι → Opens X) (V : κ → Opens X)

def firstPart : Refinement (X := X) (Sum.elim U V) U :=
  ⟨Sum.inl,fun _ => le_rfl⟩

theorem firstPart_eval (q : ℕ) (a : A F (Sum.elim U V) q) (t : Fin (q+1) → ι) :
    OrderedCech.pull F.obj (firstPart U V) q a t = a (Sum.inl ∘ t) :=
  res_id F.obj (a (Sum.inl ∘ t))

theorem firstPart_onto (F : AbSheaf X) (q : ℕ) :
    Surjective (OrderedCech.pull F.obj (firstPart U V) q) := by
  intro a
  have inj : Injective (fun t : Fin (q+1) → ι => (Sum.inl (β:=κ)) ∘ t) := by
    intro t s e
    exact funext fun i => Sum.inl.inj (congrFun e i)
  let b : A F (Sum.elim U V) q := fun s =>
    if h : ∃ t : Fin (q+1) → ι, Sum.inl ∘ t = s then
      h.choose_spec ▸ (show S F.obj (meet (X:=X) (Sum.elim U V) (Sum.inl ∘ h.choose))
        from a h.choose)
    else 0
  refine ⟨b,funext fun t => ?_⟩
  rw [firstPart_eval]
  have h : ∃ s : Fin (q+1) → ι, Sum.inl (β:=κ) ∘ s = Sum.inl ∘ t := ⟨t,rfl⟩
  dsimp only [b]
  rw [dite_eq_left h]
  have e : h.choose = t := inj h.choose_spec
  generalize_proofs pf
  revert pf
  rw [e]
  intro
  rfl

variable (empty : ∀ k (W : Opens X), W ≤ V k → ∀ s : S F.obj W, s = 0)
include empty

theorem firstPart_injective (q : ℕ) :
    Injective (OrderedCech.pull F.obj (firstPart U V) q) := by
  intro a b e
  funext t
  by_cases d : ∀ i, ∃ j : ι, Sum.inl j = t i
  · choose j h using d
    have ht : Sum.inl ∘ j = t := funext h
    subst t
    exact (firstPart_eval U V q a j).symm.trans
      ((congrFun e j).trans (firstPart_eval U V q b j))
  · push Not at d
    obtain ⟨i,z⟩ := d
    cases g : t i with
    | inl j => exact (z j g.symm).elim
    | inr k =>
      have l : meet (X:=X) (Sum.elim U V) t ≤ V k := fun x v => by
        have c := v i
        rw [g] at c
        exact c
      exact (empty k _ l _).trans (empty k _ l _).symm

theorem firstPart_cohomology (q : ℕ) :
    Surjective (onH F.obj (firstPart U V) q) := by
  intro x
  obtain ⟨a,ha,rfl⟩ := cl_surj x
  obtain ⟨b,rfl⟩ := firstPart_onto U V F q a
  have hb : d F (Sum.elim U V) q b = 0 := by
    apply firstPart_injective U V empty (q+1)
    rw [← d_pull,map_zero]
    exact ha
  exact ⟨cl b hb,cl_pull _ _ _⟩
end Extra

end JetCohomology
end ANNS.ChapterIV.SteinLimit
