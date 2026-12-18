module

public import Oka.AnalyticPullbackStructure
public import Oka.AnalyticGermMaps

/-! Pairing into the full analytic fibre product from a reduced test space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable {W : Type} [TopologicalSpace W] {D : Functions W}
variable {i : TopCat.of W ⟶ TopCat.of X} {j : TopCat.of W ⟶ TopCat.of Z}
variable (d : Atlas D) (s : Grauert.Map D A i) (t : Grauert.Map D C j)
variable (e : ∀ w : W, f (i w) = r (j w))

include e in
omit [T2Space Y] in
theorem lands (w : W) : pairArrow i j w ∈ space u v a c :=
  (mem u v a c _).mpr (e w)

abbrev arrow : TopCat.of W ⟶ TopCat.of (space u v a c) :=
  ClosedQuotient.into (pairArrow i j) (lands u v a c e)

abbrev pairing : Grauert.Map D (reduced u v a c) (arrow u v a c e) :=
  ClosedQuotient.intoMap (lands u v a c e) (pairMap a c d s t)

abbrev pairLift := fromReduced (thick u v a c b) (pairing u v a c d s t e)

/-- A reduced test space maps uniquely to the quotient. Both the point map
and the morphism on the full structure sheaves are included. -/
abbrev Morphism (D : Functions W) :=
  Σ k : TopCat.of W ⟶ TopCat.of (space u v a c),
    Σ l : Grauert.Map D (reduced u v a c) k, Layers.Lift (unthick D) (thick u v a c b) l

theorem ext (m n : Morphism u v a c b D)
    (hi : ∀ w, first u v a c (m.1 w) = first u v a c (n.1 w))
    (hj : ∀ w, second u v a c (m.1 w) = second u v a c (n.1 w)) :
    m = n := by
  have h : m.1 = n.1 := by
    ext w : 1
    exact (graph u v a c).injective (Prod.ext (hi w) (hj w))
  obtain ⟨k,l,L⟩ := m
  obtain ⟨k',l',L'⟩ := n
  change k = k' at h
  subst k'
  have t := map_ext l l'
  subst l'
  rw [lift_unique _ L,lift_unique _ L']

include d s t e in
theorem unique :
    ∃! m : Morphism u v a c b D, (∀ w, first u v a c (m.1 w) = i w) ∧
      (∀ w, second u v a c (m.1 w) = j w) := by
  refine ⟨⟨_,_,pairLift u v a c b d s t e⟩,⟨fun _ => rfl,fun _ => rfl⟩,?_⟩
  exact fun n h => ext u v a c b _ _ h.1 h.2
end Oka.Grauert.AnalyticPullback
