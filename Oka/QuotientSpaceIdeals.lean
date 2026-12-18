module

public import Oka.AnalyticComposition
public import Oka.ClosedQuotientAnalyticFactor
public import Oka.IdealFamilyPull

/-! An ambient morphism gives a map of the closed subspaces exactly when its pulled ideal is contained in the defining ideal of the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {T : Thickening R A} {D : Thickening S B} {H : Thickening L C}
variable {f : TopCat.of X ⟶ TopCat.of Y} {j : TopCat.of Y ⟶ TopCat.of Z}
variable {g : Grauert.Map A B f} {i : Grauert.Map B C j}
variable (u : Layers.Lift T D g) (v : Layers.Lift D H i)
variable (F : IdealFamily.Ideals S) (G : IdealFamily.Ideals R)
variable (a : Atlas A) (b : Atlas B) (h : IdealFamily.Local F) (k : IdealFamily.Local G)

theorem pull_comp (K : Ideals L) : IdealFamily.pulled (u.comp v) K = IdealFamily.pulled u (IdealFamily.pulled v K) := by
  funext x
  change Ideal.map (pullAt (u.comp v) x) (K (j (f x))) =
    Ideal.map (pullAt u x) (Ideal.map (pullAt v (f x)) (K (j (f x))))
  rw [u.comp_hom,Ideal.map_map]

abbrev restrictSource := (ClosedQuotient.inclusionLift T G a k).comp u

theorem point_iff (x : zeros G) :
    F (f x.val) ≤ RingHom.ker (pullAt (restrictSource u G a k) x) ↔
      IdealFamily.pulled u F x.val ≤ G x.val := by
  rw [IdealFamily.pulled,Ideal.map_le_iff_le_comap,← ClosedQuotient.pull_kernel T G a k x]
  rw [restrictSource,Layers.Lift.comp_hom]
  rfl

theorem descent_iff :
    (∀ x : zeros G, F (f x.val) ≤ RingHom.ker (pullAt (restrictSource u G a k) x)) ↔
      IdealFamily.pulled u F ≤ G := by
  constructor
  · intro l x
    by_cases hx : x ∈ zeros G
    · exact (point_iff u F G a k ⟨x,hx⟩).mp (l ⟨x,hx⟩)
    have t : G x = ⊤ := not_not.mp hx
    rw [t]
    exact le_top
  exact fun l x => (point_iff u F G a k x).mpr (l x.val)

theorem lands (l : IdealFamily.pulled u F ≤ G) (x : zeros G) : f x.val ∈ zeros F := by
  intro t
  apply x.property
  have e : IdealFamily.pulled u F x.val = ⊤ := by rw [IdealFamily.pulled,t,Ideal.map_top]
  exact top_unique (e.ge.trans (l x.val))
end Oka.Grauert.QuotientSpace
