module

public import Oka.HyperPlacedMap
public import Oka.HyperCochainDiagram

/-! Placement in a fixed degree preserves short exact sequences and maps diagrams over an additive functor to diagrams of complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (J : C ⥤ D) [J.Additive]
open HomologicalComplex
variable {S : ShortComplex D} {T : ShortComplex C} (i : ℤ)

theorem place_exact (s : T.ShortExact) :
    (forgetSeq (T.map (place C i))).ShortExact :=
  s.map_of_exact (single C (.up ℤ) i)

def place_diagram (d : S ⟶ T.map J) :
    Diagram J (S.map (place D i)) (T.map (place C i)) where
  left := placedMap J d.τ₁ i
  middle := placedMap J d.τ₂ i
  right := placedMap J d.τ₃ i
  fst := placedMap_natural J _ i _ S.f T.f d.comm₁₂.symm
  snd := placedMap_natural J _ i _ S.g T.g d.comm₂₃.symm
end Oka.Grauert.Hyper.Exchange
