module

public import Oka.NormalizeFunctor

/-! Identity and composition laws for the induced morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y]
variable (a : Atlas A) (b : Atlas B) (u : Grauert.Map B A j) (d : Dense (normalPart A j))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem idDense (a : Atlas A) : Dense (normalPart A (𝟙 (TopCat.of X))) :=
  dense_normal a

theorem induced_id : induced a a (Grauert.Map.id A) (idDense a) = 𝟙 _ := by
  symm
  apply induced_unique
  rw [Category.id_comp,Category.comp_id]

variable [SecondCountableTopology Y]
variable {T : Type} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
variable {C : Functions T} {l : TopCat.of T ⟶ TopCat.of Y}

/-- When all three inverse images are dense, the lifts compose. -/
theorem induced_comp (c : Atlas C) (v : Grauert.Map C B l)
    (e : Dense (normalPart B l)) (k : Dense (normalPart A (l ≫ j))) :
    induced b c v e ≫ induced a b u d = induced a c (v.comp u) k := by
  apply induced_unique
  rw [Category.assoc,induced_projection,← Category.assoc,induced_projection,Category.assoc]

theorem induced_map_comp (c : Atlas C) (v : Grauert.Map C B l)
    (e : Dense (normalPart B l)) (k : Dense (normalPart A (l ≫ j))) :
    HEq ((inducedMap b c v e).comp (inducedMap a b u d)) (inducedMap a c (v.comp u) k) := by
  suffices h : ∀ {s t : TopCat.of (Branch C) ⟶ TopCat.of (Branch A)}
      (_ : s = t) (f : Grauert.Map (functions C) (functions A) s)
      (g : Grauert.Map (functions C) (functions A) t), HEq f g from
    h (induced_comp a b u d c v e k) _ _
  rintro _ _ rfl f g
  exact heq_of_eq (SteinFactor.map_unique f g)
end Oka.Grauert.Normalize
