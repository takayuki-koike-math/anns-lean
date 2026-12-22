module

public import ANNS.ChapterIII.RemmertEquivalence

/-! # ANNS III.2.184. Charts for the entire direct image of the structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

open Set Filter
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer Oka.Stein
open scoped Topology
variable {X Y Z : AnalyticSpace} {I : Type} [Fintype I]
variable {p : X} {U : Opens X} {L : Set X}
variable (H : Forster.HolomorphicallyConvex X)

abbrev base (X : AnalyticSpace) := Convexity.Space X.A
abbrev sheaf (X : AnalyticSpace) := Evaluated.direct (Y := base X) X.R (pointMap X)
abbrev constants (X : AnalyticSpace) : ℂ →+* Coeff (sheaf X) (⊤ : Opens (base X)) := X.scalars
abbrev values (H : Forster.HolomorphicallyConvex X) : Evaluated (sheaf X) :=
  Evaluated.image X.T (Convexity.descent (reduced_convex H) X.atlas)

theorem first_values :
    Evaluated.Values (f := pointMap X) X.evaluations (values H) (𝟙 (sheaf X)) :=
  Evaluated.image_values X.T (Convexity.descent (reduced_convex H) X.atlas)

theorem chart_at {V : Opens X} {K : AnalyticSpace}
    (q : OpenPart.space V ⟶ K) (t : SteinProjection q)
    (d : ∀ x : V, ∀ z, pointMap X x.val = pointMap X z → z ∈ V)
    (b : ∀ x y : V, q.base x = q.base y ↔ pointMap X x.val = pointMap X y.val)
    (x : V) :
    ∃ (K : AnalyticSpace) (j : TopCat.of K ⟶ TopCat.of (base X))
      (σ : Ringed.Arrow K.R (sheaf X) j), Evaluated.Compatible K.T (values H) σ ∧
        (∀ z : ℂ, pull σ (⊤ : Opens (base X)) (constants X z) = K.scalars z) ∧ pointMap X x.val ∈ Set.range j := by
  let a := OpenPart.inclusion (X := X) V
  obtain ⟨j,u,w,v⟩ := Evaluated.open_quotient (a := a.base) (p := pointMap X) (q := q.base)
    (OpenPart.immersion V).embedding (Convexity.quotient X.A) t.quotient
    (fun y z e => ⟨⟨z,d y z e⟩,rfl⟩) b
  have l := Evaluated.lifts_of_iso (k := j) t.structure_iso
    (Evaluated.square (W := base X) (p := pointMap X) a.lift.σ w)
  refine ⟨K,j,l.arrow,⟨⟨u,?_⟩,?_⟩,?_,q.base x,Evaluated.square_point w x⟩
  · intro P r
    exact l.bijective (Evaluated.square_bijective (W := base X) (p := pointMap X)
      a.lift.σ w v (SteinModel.open_sections V) r)
  · exact l.values t.onto a.values q.values (first_values H)
  · exact fun z => l.constant ((a.constants z).trans (q.constants z).symm)

theorem cover : Evaluated.Covered (values H) (constants X) := by
  intro y
  obtain ⟨x,rfl⟩ := (Convexity.quotient X.A).surjective y
  obtain ⟨I,i,s,V,D,L,hx,c,e⟩ := around H x
  let f := Coordinates.morphism s
  let g := cutMap f V D e
  let k := cut_proper f V D c e
  exact chart_at H (SteinModel.first g k) (SteinModel.is_projection g k)
    (saturated H f V D c e (tuple_same s)) (same H f V D c e (tuple_same s)) ⟨x,hx⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RemmertModel

