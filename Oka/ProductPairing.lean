module

public import Oka.ProductTestCriterion
public import Oka.ProductEqualizer

/-! The universal property for holomorphic maps into the product and analyticity of graphs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable (a : Atlas A) (b : Atlas B)
variable {f : TopCat.of Z ⟶ TopCat.of X} {g : TopCat.of Z ⟶ TopCat.of Y}


abbrev pairArrow (f : TopCat.of Z ⟶ TopCat.of X) (g : TopCat.of Z ⟶ TopCat.of Y) :
    TopCat.of Z ⟶ TopCat.of (X × Y) := TopCat.ofHom
  ⟨fun z => (f z,g z),f.hom.continuous.prodMk g.hom.continuous⟩

def pairMap (c : Atlas C) (u : Map C A f) (v : Map C B g) :
    Map C (product a b) (pairArrow f g) := by
  apply Map.ofPull
  intro W t
  apply by_tests c
  intro z K fK r hr
  obtain ⟨U,_,hU,hu⟩ := a (f z) ⊤ trivial
  obtain ⟨V,_,hV,hv⟩ := b (g z) ⊤ trivial
  let x : U := ⟨f z,hU⟩
  let y : V := ⟨g z,hV⟩
  obtain ⟨I,fi,s,P,hp,hs⟩ := IsStein.coordinates hu x
  obtain ⟨J,fj,w,Q,hq,hw⟩ := IsStein.coordinates hv y
  obtain ⟨l,hl,el⟩ := pull_tuple u hU s hr
  obtain ⟨m,hm,em⟩ := pull_tuple v hV w hr
  let q : W := ⟨pairArrow f g z,z.property⟩
  obtain ⟨d,hd,ed⟩ := regular a b t q (test_on_open s x (hs.repr x hp))
    (test_on_open w y (hw.repr y hq))
  let H := fun z => (l z,m z)
  exact ⟨d ∘ H,hd.comp_of_eq (hl.prod hm)
    (Prod.ext el.self_of_nhds.symm em.self_of_nhds.symm),by
      filter_upwards [el,em,((pairArrow f g).hom.continuous.tendsto z.val).eventually ed]
        with i ei ej e h
      exact (e h).trans (congrArg d (Prod.ext ei ej))⟩

theorem lift_iff (c : Atlas C) (j : TopCat.of Z ⟶ TopCat.of (X × Y)) :
    Nonempty (Map C (product a b) j) ↔
      Nonempty (Map C A (j ≫ left X Y)) ∧ Nonempty (Map C B (j ≫ right X Y)) :=
  ⟨fun ⟨u⟩ => ⟨⟨u.comp (fstMap a b)⟩,⟨u.comp (sndMap a b)⟩⟩,
    fun ⟨⟨u⟩,⟨v⟩⟩ => ⟨pairMap a b c u v⟩⟩

theorem graph [T2Space Y] {k : TopCat.of X ⟶ TopCat.of Y} (h : Map A B k) :
    AnalyticSubset (product a b) {x | k x.1 = x.2} :=
  Cartesian.equalizer ((fstMap a b).comp h) (sndMap a b) b
end Oka.Grauert.Cartesian
