module

public import Oka.AnalyticSpaceRepresentPredicate

/-! Compatible families of chart germs are closed under all the ring operations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem.Cover
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}
variable (c : Cover F) {P Q : Opens (Points F)} {i j : Y}

def sections (P : Opens (Points F)) : Subring (∀ x : P, Values c x.val) where
  carrier := {s | Regular s}
  zero_mem' := ⟨fun _ => ⟨0,fun _ => map_zero _⟩,
    fun _ _ _ _ _ _ _ _ _ => (map_zero _).trans (map_zero _).symm⟩
  one_mem' := ⟨fun _ => ⟨1,fun _ => map_one _⟩,
    fun _ _ _ _ _ _ _ _ _ => (map_one _).trans (map_one _).symm⟩
  neg_mem' := by
    intro s h
    constructor
    · intro i
      obtain ⟨a,r⟩ := h.1 i
      refine ⟨-a,fun x => ?_⟩
      exact (map_neg _ _).trans (congrArg Neg.neg (r x))
    intro i j T f g e x p q
    exact (map_neg _ _).trans ((congrArg Neg.neg (h.2 i j f g e x p q)).trans
      (map_neg _ _).symm)
  add_mem' := by
    intro s t h k
    constructor
    · intro i
      obtain ⟨a,r⟩ := h.1 i
      obtain ⟨b,w⟩ := k.1 i
      refine ⟨a + b,fun x => ?_⟩
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (r x) (w x))
    intro i j T f g e x p q
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) (h.2 i j f g e x p q) (k.2 i j f g e x p q)).trans
        (map_add _ _ _).symm)
  mul_mem' := by
    intro s t h k
    constructor
    · intro i
      obtain ⟨a,r⟩ := h.1 i
      obtain ⟨b,w⟩ := k.1 i
      refine ⟨a * b,fun x => ?_⟩
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (r x) (w x))
    intro i j T f g e x p q
    exact (map_mul _ _ _).trans
      ((congrArg₂ (· * ·) (h.2 i j f g e x p q) (k.2 i j f g e x p q)).trans
        (map_mul _ _ _).symm)
end Problem.Cover
end Oka.Grauert.AnalyticSpace
