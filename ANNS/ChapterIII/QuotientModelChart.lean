module

public import ANNS.ChapterIII.QuotientModelInverse

/-! # Local inverses are charts for the quotient sheaf. -/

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

namespace Inverse
open Oka.Stein.Open
variable (s : Inverse m V)
    (e : IsLocalHomeomorph m) (hs : Surjective m) (a : Moves A m)
    {D : Opens V}

include a in
theorem chart : Chart (onOpen (target A e.isOpenMap hs) V) A s.back where
  emb := s.embedding e
  pull := by
    intro D U h b
    let f : up V D → ℂ := fun y => A.ev ⟨s.back (point y),h (inside y)⟩ b
    exact ⟨(show functions A m (up V D) from ⟨f,s.regular e a h b⟩),fun _ _ => rfl⟩
  forward := by
    intro D f
    let g : functions A m (up V D) := f
    obtain ⟨b,hb⟩ := g.property
    let U : Opens X := ⟨s.back '' (D : Set V),(s.embedding e).isOpenMap _ D.isOpen⟩
    have l : U ≤ pre m (up V D) := by
      rintro _ ⟨x,hx,rfl⟩
      show m (s.back x) ∈ up V D
      rw [s.right]
      exact (up_mem _ _).mpr hx
    refine ⟨U,ρ A.R l b,rfl,fun x hx => ?_⟩
    let y : up V D := ⟨x.val.val,(up_mem _ _).mpr x.property⟩
    exact (congrArg g.val (Subtype.ext (s.right x.val).symm : y =
      over m _ ⟨s.back x.val,l hx⟩)).trans
      ((hb _).symm.trans (A.res l ⟨s.back x.val,hx⟩ b).symm)

def arrow (s : Inverse m V) : TopCat.of (↥V) ⟶ TopCat.of X := TopCat.ofHom s.back

def analytic (a : Moves A m) : Map (onOpen (target A e.isOpenMap hs) V) A s.arrow :=
  Map.ofPull fun U b => by
    obtain ⟨f,hf⟩ := (s.chart e hs a).pull (U:=pre s.arrow U) (V:=U)
      (fun _ h => h) b
    exact ⟨f,fun y => hf y y.property⟩

end Inverse
end ANNS.ChapterIII.SteinCover.QuotientModel
