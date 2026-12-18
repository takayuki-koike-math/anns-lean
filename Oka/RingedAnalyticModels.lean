module

public import Oka.RingedAnalyticCompose
public import Oka.RingedAnalyticStructure
public import Oka.AnalyticSpaceEquationsLocal

/-! Equivalence with neighbourhoods cut out by finite systems of holomorphic equations on open subsets of affine spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticSpace
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}

/-- Local model by finitely many equations, with no condition on their radical. -/
def ByEquations (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ y : Y, ∃ (I : Type) (_ : Fintype I) (V : Opens (Coordinates.space I))
    (J : Type) (_ : Fintype J) (v : J → Coeff (OpenPart.space V).R ⊤)
    (j : TopCat.of (Coordinates.zeroIdeal v).space ⟶ TopCat.of Y)
    (τ : Arrow (Coordinates.zeroIdeal v).space.R S j),
    OpenChart τ ∧ ComplexMap τ (Coordinates.zeroIdeal v).space.scalars c ∧ y ∈ Set.range j

theorem ByEquations.analytic (h : ByEquations S c) : LocallyAnalytic S c := by
  intro y
  obtain ⟨I,t,V,J,r,v,j,τ,i,a,e⟩ := h y
  exact ⟨(Coordinates.zeroIdeal v).space,j,τ,i,a,e⟩

theorem LocallyAnalytic.equations_in (h : LocallyAnalytic S c) (y : Y) (P : Opens Y) (p : y ∈ P) :
    ∃ (I : Type) (_ : Fintype I) (V : Opens (Coordinates.space I))
      (J : Type) (_ : Fintype J) (v : J → Coeff (OpenPart.space V).R ⊤)
      (j : TopCat.of (Coordinates.zeroIdeal v).space ⟶ TopCat.of Y)
      (τ : Arrow (Coordinates.zeroIdeal v).space.R S j),
      OpenChart τ ∧ ComplexMap τ (Coordinates.zeroIdeal v).space.scalars c ∧
        y ∈ Set.range j ∧ Set.range j ⊆ P := by
  obtain ⟨K,j,τ,i,a,x,rfl⟩ := h y
  obtain ⟨I,t,V,J,r,v,l,k,⟨z,e⟩,m⟩ := Coordinates.equation_chart_in x (pre j P) p
  have u : ComplexMap l.lift.σ (Coordinates.zeroIdeal v).space.scalars K.scalars := l.constants
  refine ⟨I,t,V,J,r,v,l.base ≫ j,compose l.lift.σ τ,(OpenChart.of_immersion k).comp i,
    u.comp a,⟨z,congrArg j e⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact m (Set.mem_range_self w)

theorem LocallyAnalytic.by_equations (h : LocallyAnalytic S c) : ByEquations S c := by
  intro y
  obtain ⟨I,t,V,J,r,v,j,τ,i,a,e,_⟩ := h.equations_in y ⊤ trivial
  exact ⟨I,t,V,J,r,v,j,τ,i,a,e⟩

theorem locallyAnalytic_iff : LocallyAnalytic S c ↔ ByEquations S c :=
  ⟨LocallyAnalytic.by_equations,ByEquations.analytic⟩
end Oka.Grauert.Ringed

