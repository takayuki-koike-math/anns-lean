module

public import Oka.RingedAnalyticModels
public import Oka.AnalyticSpaceEquationsPoints

/-! Complex analytic spaces defined by finite systems of ordinary holomorphic functions, using just a topological space and a sheaf of complex algebras. -/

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

/-- Local models tested by an open embedding, a pullback of rings over the
complex numbers, and bijections of stalks. No global topological axioms. -/
def IsComplexSpace (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y))
    (c : ℂ →+* Coeff S ⊤) : Prop :=
  ∀ y : Y, ∃ (D : LocalModel) (j : TopCat.of D.space ⟶ TopCat.of Y)
    (τ : Arrow D.space.R S j), Topology.IsOpenEmbedding j ∧
      ComplexMap τ D.space.scalars c ∧ (∀ x, Function.Bijective (scalar τ x)) ∧
      y ∈ Set.range j

theorem IsComplexSpace.analytic (b : IsComplexSpace S c) : LocallyAnalytic S c := by
  intro y
  obtain ⟨D,j,τ,i,a,k,p⟩ := b y
  exact ⟨D.space,j,τ,OpenChart.of_stalk i k,a,p⟩

theorem LocallyAnalytic.models (h : LocallyAnalytic S c) (y : Y) (P : Opens Y) (p : y ∈ P) :
    ∃ (D : LocalModel) (j : TopCat.of D.space ⟶ TopCat.of Y)
      (τ : Arrow D.space.R S j), OpenChart τ ∧ ComplexMap τ D.space.scalars c ∧
        y ∈ Set.range j ∧ Set.range j ⊆ P := by
  obtain ⟨I,t,V,J,r,v,j,τ,i,a,e,l⟩ := h.equations_in y P p
  refine ⟨LocalModel.ofSections V v,?_⟩
  rw [LocalModel.space_eq]
  exact ⟨j,τ,i,a,e,l⟩

theorem LocallyAnalytic.complexSpace (b : LocallyAnalytic S c) : IsComplexSpace S c := by
  intro y
  obtain ⟨D,j,τ,i,a,e,_⟩ := b.models y ⊤ trivial
  exact ⟨D,j,τ,i.embedding,a,i.stalk_bijective,e⟩

theorem isComplexSpace_iff : IsComplexSpace S c ↔ LocallyAnalytic S c :=
  ⟨IsComplexSpace.analytic,LocallyAnalytic.complexSpace⟩

theorem IsComplexSpace.of_space (K : AnalyticSpace) : IsComplexSpace K.R K.scalars :=
  (LocallyAnalytic.model K).complexSpace

theorem IsComplexSpace.of_model (D : LocalModel) :
    IsComplexSpace D.space.R D.space.scalars := of_space D.space
end Oka.Grauert.Ringed
