module

public import Oka.AnalyticSpaceSteinProjection
public import Oka.SteinFactorUniqueness

/-! The universal property and uniqueness of a Stein factorization in the category of analytic spaces, without assuming reducedness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}

/-- Both arrows are proper. The second one has finite fibres. -/
structure IsSteinFactorization (f : X ⟶ Y) (q : X ⟶ W) (k : W ⟶ Y) : Prop where
  factor : q ≫ k = f
  projection : SteinProjection q
  proper : IsProperMap k.base
  finite : FiniteOver k.base

namespace IsSteinFactorization
variable (h : IsSteinFactorization f q k)
include h

theorem underlying : q.base ≫ k.base = f.base :=
  congrArg (fun u : X ⟶ Y => u.base) h.factor

theorem source_proper : IsProperMap f.base := h.underlying ▸ h.proper.comp h.projection.proper

theorem fibre_eq (x y : X) :
    q.base x = q.base y ↔ SteinFactor.point f.base x = SteinFactor.point f.base y :=
  ⟨SteinFactor.component_of_same h.underlying h.projection.connected,
    SteinFactor.point_constant h.finite.finite h.underlying x y⟩

theorem underlying_homeomorph :
    ∃ r : SteinFactor.Middle f.base ≃ₜ W, ∀ x, r (SteinFactor.point f.base x) = q.base x :=
  SteinFactor.compare_homeo h.projection.proper h.projection.onto h.projection.connected
    h.finite.finite h.underlying

theorem universal (u : X ⟶ Z) (v : Z ⟶ Y) (e : u ≫ v = f)
    (b : ∀ y, (Fiber v.base y).Finite) :
    ∃! r : W ⟶ Z, q ≫ r = u ∧ r ≫ v = k := by
  have t : u.base ≫ v.base = f.base := congrArg (fun m : X ⟶ Y => m.base) e
  obtain ⟨r,d,l⟩ := h.projection.descend u
    (fun x y z => SteinFactor.point_constant b t x y ((h.fibre_eq x y).mp z))
  let _ := h.projection.epi
  refine ⟨r,⟨d,(cancel_epi q).mp ?_⟩,fun j p => l j p.1⟩
  rw [← Category.assoc,d,e,h.factor]

variable {u : X ⟶ Z} {v : Z ⟶ Y}

theorem unique (g : IsSteinFactorization f u v) :
    ∃! e : W ≅ Z, q ≫ e.hom = u ∧ e.hom ≫ v = k := by
  obtain ⟨r,⟨d,l⟩,a⟩ := h.universal u v g.factor g.finite.finite
  obtain ⟨t,⟨p,_⟩,_⟩ := g.universal q k h.factor h.finite.finite
  let _ := h.projection.epi
  let _ := g.projection.epi
  have x : r ≫ t = 𝟙 W := (cancel_epi q).mp (by rw [← Category.assoc,d,p,Category.comp_id])
  have y : t ≫ r = 𝟙 Z := (cancel_epi u).mp (by rw [← Category.assoc,p,d,Category.comp_id])
  exact ⟨⟨r,t,x,y⟩,⟨d,l⟩,fun e w => Iso.ext (a e.hom w)⟩
end IsSteinFactorization
end Oka.Grauert.AnalyticSpace
