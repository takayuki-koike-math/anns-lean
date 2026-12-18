module

public import Oka.RingedAnalyticStructure
public import Oka.IdealSteinRadical

/-! Local finite equations in the full structure sheaf, and a criterion in terms of the coherent ideal of all vanishing sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.LocallyAnalytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable {K : AnalyticSpace} {j : TopCat.of K ⟶ TopCat.of Y} {τ : Arrow K.R S j}
variable {U V : Opens X} {P Q : Opens Y}
variable (b : LocallyAnalytic S c)

/-- Local finite equations in the given sheaf, evaluated by the unique complex characters. -/
def Equations (E : Set Y) : Prop :=
  ∀ y, ∃ P : Opens Y, y ∈ P ∧ ∃ (I : Type) (_ : Fintype I) (s : I → Coeff S P),
    ∀ x : P, x.val ∈ E ↔ ∀ i, b.value x (s i) = 0

variable {E : Set Y}

theorem analytic_iff : b.Equations E ↔ AnalyticSubset b.functions E := by
  constructor
  · intro h
    apply analytic_iff_equations.mpr
    intro y
    obtain ⟨P,v,I,r,s,l⟩ := h y
    exact ⟨P,v,I,r,fun i => b.thick.map P (s i),l⟩
  intro h y
  obtain ⟨P,v,I,r,s,l⟩ := IdealFamily.analytic b.thick b.atlas h y
  refine ⟨P,v,I,r,s,fun x => ?_⟩
  exact (show x.val ∈ E ↔ x.val ∈ IdealFamily.zeros (Components.along b.thick E) from
    by rw [IdealFamily.zeros_along b.thick h.closed]).trans
    (l.zeros_iff b.thick b.atlas x.val x.property)

theorem equations_iff_coherent :
    b.Equations E ↔ IsClosed E ∧ Coherent S (b.ideal E) := by
  rw [b.analytic_iff]
  refine ⟨fun h => ⟨h.closed,b.ideal_coherent h⟩,fun ⟨e,h⟩ => ?_⟩
  have l : IdealFamily.Local (Components.along b.thick E) := by
    intro y
    obtain ⟨P,i,I,r,s,k⟩ := Stein.Thickening.generating h.1 y
    exact ⟨P,i,I,r,fun z => (s z).val,fun _ hx => Components.along_eq b.thick hx s k⟩
  have u := l.analytic b.thick b.atlas
  rwa [IdealFamily.zeros_along b.thick e] at u

theorem vanishing_iff (s : Coeff S P) :
    s ∈ (Nullstellensatz.vanishing b.thick E).obj (op P) ↔
      ∀ x : P, x.val ∈ E → b.value x s = 0 := Iff.rfl
end Oka.Grauert.Ringed.LocallyAnalytic
