module

public import ANNSUedaBridge.FormalTensorScalar
public import ANNS.ChapterII.PullbackStalkMono
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat

/-! # ANNS IV.2.19. Flatness of the actual germ ring by the equational criterion -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

/-- IV.2.19, last assertion. The equational criterion (Stacks 00HK)
tests arbitrary modules using just scalar equations. -/
theorem flat_entry (h : IsComplexSpace R) (hj : J.IsCoherent) (p : J.base) :
    (entryAt J p).Flat := by
  let := (entryAt J p).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f a z
  obtain ⟨K,t,r,v,d,e⟩ := scalar_syzygies h hj p f a z
  let q := (Fintype.equivFin K).symm
  refine ⟨_,fun i j => r (q j) i,fun j => v (q j),?_,fun j => d (q j)⟩
  intro i
  exact (e i).symm.trans (q.sum_comp (fun k => entryAt J p (r k i) * v k)).symm

theorem flat_stalk (h : IsComplexSpace R) (hj : J.IsCoherent) (p : J.base) :
    ((ambient J).hom.stalkMap p).hom.Flat := by
  rw [ambient_stalk]
  exact flat_entry h hj p

theorem flatAt (h : IsComplexSpace R) (hj : J.IsCoherent) :
    ∀ p, PullbackStalk.FlatAt (ambient J) p := fun p => flat_stalk h hj p

theorem pull_exact (h : IsComplexSpace R) (hj : J.IsCoherent) :
    ExactFunctor (pull J) :=
  PullbackStalk.exact_of_stalk (ambient J) (flatAt h hj)


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
