module

public import ANNSUedaBridge.CompletedFunctions

/-! # ANNS IV.2.28. The actual analytic-to-formal and finite maps on derived H¹. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

def atOrder (n : ℕ) (p : C) : Series p →+ R p n where
  toFun a := a n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem regular_atOrder (n : ℕ) {a : ∀ p : U,Series p.val} (h : (completed C).pred a) :
    (jets C n).pred (U := U) (fun p => atOrder n p.val (a p)) := h.1 n

def expand (p : C) : Stalk p.val →+ Series p where
  toFun a n := projection n p a
  map_zero' := funext (fun n => map_zero (projection n p))
  map_add' a b := funext (fun n => map_add (projection n p) a b)

theorem regular_expand {a : ∀ p : U,Stalk p.val.val} (h : (convergent C).pred a) :
    (completed C).pred (U := U) (fun p => expand p.val (a p)) :=
  ⟨fun n => projects n h,fun _ _ _ _ => rfl⟩

theorem regular_cut (h : m ≤ n) {a : ∀ p : U,R p.val n} (ha : (jets C n).pred a) :
    (jets C m).pred (U := U) (fun p => cut p.val h (a p)) :=
  (truncate C h U ⟨a,ha⟩).property

def coefficient (C : Set X) (n : ℕ) : (completed C).HOne →+ (jets C n).HOne :=
  (completed C).induce (jets C n) (atOrder n) (regular_atOrder n)

def transition (C : Set X) (h : m ≤ n) : (jets C n).HOne →+ (jets C m).HOne :=
  (jets C n).induce (jets C m) (fun p => cut p h) (regular_cut h)

/-- Analytic to formal in the first derived cohomology of the two sheaves. -/
def rhoHat (C : Set X) : (convergent C).HOne →+ (completed C).HOne :=
  (convergent C).induce (completed C) expand regular_expand

def level (c : Cycle (completed C) T) (n : ℕ) : Cycle (jets C n) T :=
  c.transform (jets C n) (atOrder n) (regular_atOrder n)

theorem level_class (c : Cycle (completed C) T) (n : ℕ) :
    (level c n).cohomology = coefficient C n c.cohomology :=
  c.transformed _ _ _

theorem next_level (c : Cycle (completed C) T) (h : m ≤ n) (i j : I) (p : C)
    (hi : p ∈ T i) (hj : p ∈ T j) :
    cut p h ((level c n).val i j p hi hj) = (level c m).val i j p hi hj :=
  (c.regular i j).2 ⟨p,hi,hj⟩ m n h

theorem transition_coefficient (h : m ≤ n) (x : (completed C).HOne) :
    transition C h (coefficient C n x) = coefficient C m x := by
  obtain ⟨_,_,c,rfl⟩ := Cycle.represents x
  rw [← level_class,← level_class]
  exact (level c n).induce (level c m) _ (regular_cut h) (next_level c h)

theorem coefficient_rhoHat (x : (convergent C).HOne) (n : ℕ) :
    coefficient C n (rhoHat C x) = restriction C n x := by
  obtain ⟨_,_,c,rfl⟩ := Cycle.represents x
  let a := c.transform (completed C) expand regular_expand
  have ha : a.cohomology = rhoHat C c.cohomology := c.transformed _ _ _
  rw [← ha,← level_class]
  exact c.transformed _ _ (projects n)

end JetSystem
end
end ANNS.ChapterIV.JetTopology
