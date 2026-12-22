module

public import Oka.EmbeddedStein
public import Oka.SteinFactorBasis

/-! # Descent predicate for the scalar sheaf on a quotient. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


/-- A scalar function on an open of the target is regular exactly when
its pullback is represented by a section of the source. -/
def Regular (A : Functions X) (m : TopCat.of X ⟶ TopCat.of Y) (f : V → ℂ) : Prop :=
  ∃ a : Coeff A.R (pre m V), ∀ x : pre m V, A.ev x a = f ⟨m x,x.property⟩

theorem glue {g : U → ℂ}
    (h : ∀ x : U, ∃ (W : Opens X) (i : W ≤ U), x.val ∈ W ∧
      ∃ a : Coeff A.R W, ∀ y : W, A.ev y a = g ⟨y.val,i y.property⟩) :
    ∃ a : Coeff A.R U, ∀ y : U, A.ev y a = g y := by
  let F : X → ℂ := fun x => if hx : x ∈ U then g ⟨x,hx⟩ else 0
  have e (x : U) : F x.val = g x := dite_eq_left x.property
  obtain ⟨a,ha⟩ := A.glue (U:=U) (f:=F) (by
    intro x hx
    obtain ⟨W,i,hx,a,ha⟩ := h ⟨x,hx⟩
    exact ⟨W,i,hx,a,fun y => (ha y).trans (e ⟨_,i y.property⟩).symm⟩)
  exact ⟨a,fun y => (ha y).trans (e y)⟩

def predicate (A : Functions X) (m : TopCat.of X ⟶ TopCat.of Y) :
    TopCat.LocalPredicate (X := TopCat.of Y) (fun _ => ℂ) where
  pred := Regular A m
  res := by
    rintro W V i f ⟨a,ha⟩
    have l : pre m W ≤ pre m V := fun _ h => i.le h
    exact ⟨ρ A.R l a,fun x => (A.res l x a).trans (ha _)⟩
  locality := by
    intro V f h
    apply glue (g:=fun x : pre m V => f ⟨m x,x.property⟩)
    intro x
    obtain ⟨W,hw,i,a,ha⟩ := h ⟨m x,x.property⟩
    exact ⟨pre m W,fun _ h => i.le h,hw,a,ha⟩

end ANNS.ChapterIII.SteinCover.QuotientModel
