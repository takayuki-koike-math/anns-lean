module

public import ANNSUedaBridge.PointedModelProposition
public import ANNSUedaBridge.FiniteModelGlobal
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # ANNS IV.1.14. Maps from the model defined by the zero ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

open RedCpxSp
variable {X Y Z : RedCpxSp} {A B C : ANM} {R S T : LocRingSpC}

/-- The zero ideal marks all of the reduced source space. -/
abbrev whole (X : RedCpxSp) : ANM where
  X := X.X
  complex := X.complex
  reduced := X.reduced
  I := DefiningIdeal.zero X.X
  coherent := DefiningIdeal.zero_coherent X.complex.coherent

theorem whole_support (X : RedCpxSp) : (whole X).support = Set.univ := by
  ext p
  change p ∈ (DefiningIdeal.zero X.X).support ↔ _
  rw [DefiningIdeal.mem_support,DefiningIdeal.zero_atPoint]
  exact iff_of_true bot_ne_top trivial

theorem whole_centered (a : T ⟶ X.X) : (whole X).Centered a :=
  fun _ => (whole_support X).ge trivial

theorem whole_id_centered (X : RedCpxSp) : (whole X).Centered (𝟙 X.X) :=
  whole_centered _

theorem whole_dom (f : Rep (whole X) A) : f.dom = ⊤ :=
  top_unique fun _ _ => f.covers ((whole_support X).ge trivial)

/-- Evaluation on the whole source. -/
def evaluate (f : whole X ⟶ A) : X.X ⟶ A.X :=
  act f (𝟙 X.X) (whole_id_centered X)

theorem evaluate_at (f : whole X ⟶ A) (a : T ⟶ X.X) :
    act f a (whole_centered a) = a ≫ evaluate f :=
  (act_congr f _ _ (Category.comp_id a).symm).trans
    (act_pre f (whole_id_centered X) a)

theorem evaluate_id (X : RedCpxSp) : evaluate (𝟙 (whole X)) = 𝟙 X.X :=
  act_id (whole_id_centered X)

theorem evaluate_injective (X : RedCpxSp) (A : ANM) :
    Injective (evaluate (X:=X) (A:=A)) := by
  intro f g e
  obtain ⟨r,rfl⟩ := representative f
  obtain ⟨s,rfl⟩ := representative g
  apply Rep.arrow_eq.mpr
  apply Rep.Agree.of_forall
  intro T a k l
  exact (evaluate_at r.arrow a).trans ((congrArg (fun u => a ≫ u) e).trans
    (evaluate_at s.arrow a).symm)

theorem evaluate_comp (f : whole X ⟶ whole Y) (g : whole Y ⟶ A) :
    evaluate (f ≫ g) = evaluate f ≫ evaluate g :=
  (act_comp f g (whole_id_centered X)).trans (evaluate_at g (evaluate f))

end ANM
end
end ANNS.ChapterIV